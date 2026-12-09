// The Seaport app's order logic (src/apps/seaport-orders.js): the ABI
// against the selectors of the deployed contract's ABI, listings and offers
// as validate() encodes them, classification, prices over time, the
// fulfillBasicOrder parameters, order states and sales from OrderFulfilled.
import { test } from "node:test";
import assert from "node:assert/strict";
import { Interface, getAddress } from "ethers";
import * as O from "../src/apps/seaport-orders.js";
import { dnsName } from "../src/apps/seaport-nft.js";

const iface = new Interface(O.SEAPORT_ABI);
const SELLER = getAddress("0x00000000000000000000000000000000000000a1");
const BUYER = getAddress("0x00000000000000000000000000000000000000b2");
const NFT = getAddress("0x0000000000000000000000000000000000000c03");
const TUSD = getAddress("0x0000000000000000000000000000000000000d04");

test("ABI: selectors and topics of Seaport 1.6 (from the contract's ABI in the registry data)", () => {
  const want = {
    cancel: "0xfd9f1e10", fulfillBasicOrder: "0xfb0f3ee1", fulfillOrder: "0xb3a34c4c", getCounter: "0xf07ec373", getOrderHash: "0x79df72bd",
    getOrderStatus: "0x46423aa7", incrementCounter: "0x5b34b966", information: "0xf47b7740", validate: "0x88147732",
  };
  for (const [n, s] of Object.entries(want)) assert.equal(iface.getFunction(n).selector, s, n);
  assert.equal(iface.getEvent("OrderValidated").topicHash, "0xf280791efe782edcf06ce15c8f4dff17601db3b88eb3805a0db7d77faf757f04");
  assert.equal(iface.getEvent("OrderFulfilled").topicHash, "0x9d9af8e38d66c62e2c12f0225249fd9d721c54b83f48d9352c97c6cacdcb6f31");
  assert.equal(iface.getEvent("OrderCancelled").topicHash, "0x6bacc01dbe442496068f7d234edd811f1a5f833243e0aec824f86ab861f3c90d");
  assert.equal(iface.getEvent("CounterIncremented").topicHash, "0x721c20121297512b72821b97f5326877ea8ecf4bb9948fea5bfcb6453074d37f");
});

const listing = O.listingParams({ offerer: SELLER, nft: { itemType: O.ITEM.ERC721, token: NFT, id: 42n, amount: 1n }, currency: { itemType: O.ITEM.ERC20, token: TUSD },
  price: 25n * 10n ** 18n, startTime: 1000n, endTime: 2000n, salt: 7n });

test("a listing validates as one order with an empty signature and reads back from OrderValidated", () => {
  const data = iface.encodeFunctionData("validate", [[{ parameters: listing, signature: "0x" }]]);
  const back = O.plainParams(iface.decodeFunctionData("validate", data)[0][0].parameters);
  assert.deepEqual(back, listing);
  // The event carries the same parameters.
  const log = iface.encodeEventLog("OrderValidated", ["0x" + "11".repeat(32), listing]);
  const ev = iface.parseLog(log);
  assert.deepEqual(O.plainParams(ev.args.orderParameters), listing);
  assert.equal(listing.conduitKey, O.ZERO32);
  assert.equal(listing.zone, O.ZERO);
  assert.equal(listing.orderType, O.ORDER.FULL_OPEN);
});

test("classify: listing and offer, price and proceeds", () => {
  const c = O.classify(listing);
  assert.equal(c.kind, "listing");
  assert.equal(c.nft.id, 42n);
  assert.equal(c.price(1500n), 25n * 10n ** 18n);
  const bid = O.offerParams({ offerer: BUYER, nft: { itemType: O.ITEM.ERC721, token: NFT, id: 42n, amount: 1n }, token: TUSD, price: 10n ** 19n, startTime: 1000n, endTime: 2000n, salt: 9n });
  const b = O.classify(bid);
  assert.equal(b.kind, "offer");
  assert.equal(b.currency.token, TUSD);
  assert.equal(b.price(1200n), 10n ** 19n);
  assert.equal(b.proceeds(1200n), 10n ** 19n);
  // An order offering two NFTs is neither.
  assert.equal(O.classify({ ...listing, offer: [listing.offer[0], listing.offer[0]] }).kind, "other");
  // Consideration to someone else first is not a listing.
  assert.equal(O.classify({ ...listing, consideration: [{ ...listing.consideration[0], recipient: BUYER }] }).kind, "other");
});

test("amountAt: linear in time, consideration rounds up and offer down", () => {
  const item = { startAmount: 100n, endAmount: 0n };
  assert.equal(O.amountAt(item, 0n, 3n, 0n, true), 100n);
  assert.equal(O.amountAt(item, 0n, 3n, 1n, false), 66n);
  assert.equal(O.amountAt(item, 0n, 3n, 1n, true), 67n);
  assert.equal(O.amountAt(item, 0n, 3n, 9n, true), 0n);
});

test("fulfillBasicOrder parameters: route and order type, recipients, empty signature", () => {
  const bp = O.basicParams(listing);
  assert.equal(bp.basicOrderType, 8); // ERC20_TO_ERC721_FULL_OPEN
  assert.equal(bp.considerationToken, TUSD);
  assert.equal(bp.considerationAmount, 25n * 10n ** 18n);
  assert.equal(bp.offerToken, NFT);
  assert.equal(bp.offerIdentifier, 42n);
  assert.equal(bp.totalOriginalAdditionalRecipients, 0n);
  assert.equal(bp.signature, "0x");
  iface.encodeFunctionData("fulfillBasicOrder", [bp]);
  const native1155 = O.listingParams({ offerer: SELLER, nft: { itemType: O.ITEM.ERC1155, token: NFT, id: 5n, amount: 2n }, currency: { itemType: O.ITEM.NATIVE }, price: 3n, startTime: 0n, endTime: 9n, salt: 1n });
  assert.equal(native1155.consideration[0].token, O.ZERO);
  assert.equal(O.basicParams(native1155).basicOrderType, 4); // ETH_TO_ERC1155_FULL_OPEN
  assert.equal(O.nativeValue(native1155, 5n), 3n);
  // An ERC721 offered with amount 2 or a descending price is not basic.
  assert.equal(O.basicParams({ ...listing, offer: [{ ...listing.offer[0], startAmount: 2n, endAmount: 2n }] }), null);
  assert.equal(O.basicParams({ ...listing, consideration: [{ ...listing.consideration[0], endAmount: 1n }] }), null);
});

test("cancel takes OrderComponents with the counter", () => {
  const comp = O.components(listing, 3n);
  assert.equal(comp.counter, 3n);
  assert.equal(comp.totalOriginalConsiderationItems, undefined);
  const back = iface.decodeFunctionData("cancel", iface.encodeFunctionData("cancel", [[comp]]))[0][0];
  assert.equal(back.counter, 3n);
});

test("orderState", () => {
  const st = (o) => ({ isValidated: true, isCancelled: false, totalFilled: 0n, totalSize: 0n, ...o });
  assert.equal(O.orderState({ params: listing, status: st(), now: 1500n }), "active");
  assert.equal(O.orderState({ params: listing, status: st(), now: 2000n }), "expired");
  assert.equal(O.orderState({ params: listing, status: st(), now: 999n }), "upcoming");
  assert.equal(O.orderState({ params: listing, status: st({ isCancelled: true }), now: 1500n }), "cancelled");
  assert.equal(O.orderState({ params: listing, status: st({ totalFilled: 1n, totalSize: 1n }), now: 1500n }), "filled");
  assert.equal(O.orderState({ params: listing, status: st(), now: 1500n, counterMoved: true }), "stale");
});

test("saleOf: a listing bought and an offer accepted", () => {
  const sold = O.saleOf({ offerer: SELLER, recipient: BUYER, offer: [{ itemType: 2, token: NFT, identifier: 42n, amount: 1n }],
    consideration: [{ itemType: 1, token: TUSD, identifier: 0n, amount: 25n, recipient: SELLER }] });
  assert.deepEqual([sold.seller, sold.buyer, sold.price, sold.accepted, sold.nft.id], [SELLER, BUYER, 25n, false, 42n]);
  const acc = O.saleOf({ offerer: BUYER, recipient: SELLER, offer: [{ itemType: 1, token: TUSD, identifier: 0n, amount: 10n }],
    consideration: [{ itemType: 2, token: NFT, identifier: 42n, amount: 1n, recipient: BUYER }] });
  assert.deepEqual([acc.seller, acc.buyer, acc.price, acc.accepted], [SELLER, BUYER, 10n, true]);
});

test("dnsName: NameWrapper.names DNS wire format", () => {
  assert.equal(dnsName("0x05616c69636503657468" + "00"), "alice.eth");
});
