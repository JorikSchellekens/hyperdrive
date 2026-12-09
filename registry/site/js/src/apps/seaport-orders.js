// Seaport 1.6 orders without signatures: the ABI the app uses, building
// listings and offers for `validate`, reading them back from OrderValidated
// logs, prices at a time, order status, and the parameters of
// fulfillBasicOrder. Pure functions (no DOM, no provider), tested in
// test/seaport.test.js.
//
// A Starknet account cannot make the EIP-712 signature a Seaport order
// normally carries (README, EIP-1193 provider), so the offerer calls
// `validate([order])` on-chain: Seaport skips the signature check when the
// caller is the offerer, marks the order validated and emits
// OrderValidated(orderHash, parameters). Fulfillers then pass the order with
// an empty signature.

export const ZERO = "0x0000000000000000000000000000000000000000";
export const ZERO32 = "0x" + "00".repeat(32);

/// Seaport ItemType.
export const ITEM = { NATIVE: 0, ERC20: 1, ERC721: 2, ERC1155: 3, ERC721_CRITERIA: 4, ERC1155_CRITERIA: 5 };
/// Seaport OrderType.
export const ORDER = { FULL_OPEN: 0, PARTIAL_OPEN: 1, FULL_RESTRICTED: 2, PARTIAL_RESTRICTED: 3, CONTRACT: 4 };

const OFFER = "tuple(uint8 itemType, address token, uint256 identifierOrCriteria, uint256 startAmount, uint256 endAmount)";
const CONS = "tuple(uint8 itemType, address token, uint256 identifierOrCriteria, uint256 startAmount, uint256 endAmount, address recipient)";
const HEAD = `address offerer, address zone, ${OFFER}[] offer, ${CONS}[] consideration, uint8 orderType, uint256 startTime, uint256 endTime, bytes32 zoneHash, uint256 salt, bytes32 conduitKey`;
const PARAMS = `tuple(${HEAD}, uint256 totalOriginalConsiderationItems)`;
const COMPONENTS = `tuple(${HEAD}, uint256 counter)`;
const ORDER_T = `tuple(${PARAMS} parameters, bytes signature)`;
const SPENT = "tuple(uint8 itemType, address token, uint256 identifier, uint256 amount)";
const RECEIVED = "tuple(uint8 itemType, address token, uint256 identifier, uint256 amount, address recipient)";
const BASIC = "tuple(address considerationToken, uint256 considerationIdentifier, uint256 considerationAmount, address offerer, address zone, "
  + "address offerToken, uint256 offerIdentifier, uint256 offerAmount, uint8 basicOrderType, uint256 startTime, uint256 endTime, bytes32 zoneHash, "
  + "uint256 salt, bytes32 offererConduitKey, bytes32 fulfillerConduitKey, uint256 totalOriginalAdditionalRecipients, "
  + "tuple(uint256 amount, address recipient)[] additionalRecipients, bytes signature)";

export const SEAPORT_ABI = [
  `function validate(${ORDER_T}[] orders) returns (bool)`,
  `function cancel(${COMPONENTS}[] orders) returns (bool)`,
  `function fulfillOrder(${ORDER_T} order, bytes32 fulfillerConduitKey) payable returns (bool)`,
  `function fulfillBasicOrder(${BASIC} parameters) payable returns (bool)`,
  "function getOrderStatus(bytes32 orderHash) view returns (bool isValidated, bool isCancelled, uint256 totalFilled, uint256 totalSize)",
  `function getOrderHash(${COMPONENTS} order) view returns (bytes32)`,
  "function getCounter(address offerer) view returns (uint256)",
  "function incrementCounter() returns (uint256)",
  "function information() view returns (string version, bytes32 domainSeparator, address conduitController)",
  `event OrderValidated(bytes32 orderHash, ${PARAMS} orderParameters)`,
  `event OrderFulfilled(bytes32 orderHash, address indexed offerer, address indexed zone, address recipient, ${SPENT}[] offer, ${RECEIVED}[] consideration)`,
  "event OrderCancelled(bytes32 orderHash, address indexed offerer, address indexed zone)",
  "event CounterIncremented(uint256 newCounter, address indexed offerer)",
  // Seaport's custom errors (from the contract's ABI), so reverts decode by name.
  "error BadContractSignature()", "error BadFraction()", "error BadReturnValueFromERC20OnTransfer(address token, address from, address to, uint256 amount)",
  "error BadSignatureV(uint8 v)", "error CannotCancelOrder()", "error ConsiderationLengthNotEqualToTotalOriginal()",
  "error ConsiderationNotMet(uint256 orderIndex, uint256 considerationIndex, uint256 shortfallAmount)", "error CriteriaNotEnabledForItem()",
  "error InexactFraction()", "error InsufficientNativeTokensSupplied()", "error InvalidBasicOrderParameterEncoding()",
  "error InvalidCallToConduit(address conduit)", "error InvalidConduit(bytes32 conduitKey, address conduit)", "error InvalidContractOrder(bytes32 orderHash)",
  "error InvalidERC721TransferAmount(uint256 amount)", "error InvalidMsgValue(uint256 value)", "error InvalidNativeOfferItem()",
  "error InvalidRestrictedOrder(bytes32 orderHash)", "error InvalidSignature()", "error InvalidSigner()", "error InvalidTime(uint256 startTime, uint256 endTime)",
  "error MissingItemAmount()", "error MissingOriginalConsiderationItems()", "error NativeTokenTransferGenericFailure(address account, uint256 amount)",
  "error NoContract(address account)", "error NoReentrantCalls()", "error NoSpecifiedOrdersAvailable()", "error OrderAlreadyFilled(bytes32 orderHash)",
  "error OrderIsCancelled(bytes32 orderHash)", "error OrderPartiallyFilled(bytes32 orderHash)", "error PartialFillsNotEnabledForOrder()",
  "error TokenTransferGenericFailure(address token, address from, address to, uint256 identifier, uint256 amount)", "error UnusedItemParameters()",
];

const lc = (a) => String(a).toLowerCase();
export const isNft = (t) => t === ITEM.ERC721 || t === ITEM.ERC1155;
export const isMoney = (t) => t === ITEM.NATIVE || t === ITEM.ERC20;

/// A plain object of an ethers Result (or a plain object) of OrderParameters.
export function plainParams(p) {
  const item = (i, withRecipient) => ({
    itemType: Number(i.itemType), token: i.token, identifierOrCriteria: BigInt(i.identifierOrCriteria), startAmount: BigInt(i.startAmount), endAmount: BigInt(i.endAmount),
    ...(withRecipient ? { recipient: i.recipient } : {}),
  });
  return {
    offerer: p.offerer, zone: p.zone, offer: [...p.offer].map((i) => item(i, false)), consideration: [...p.consideration].map((i) => item(i, true)),
    orderType: Number(p.orderType), startTime: BigInt(p.startTime), endTime: BigInt(p.endTime), zoneHash: p.zoneHash, salt: BigInt(p.salt),
    conduitKey: p.conduitKey, totalOriginalConsiderationItems: BigInt(p.totalOriginalConsiderationItems ?? p.consideration.length),
  };
}

/// The parameters of a fixed-price listing: `nft` { itemType, token, id,
/// amount } for `price` of `currency` { itemType (NATIVE or ERC20), token },
/// paid to the offerer. FULL_OPEN, no zone, conduit key 0 (approvals go to
/// Seaport itself), no fees.
export function listingParams({ offerer, nft, currency, price, startTime, endTime, salt }) {
  return {
    offerer, zone: ZERO,
    offer: [{ itemType: nft.itemType, token: nft.token, identifierOrCriteria: BigInt(nft.id), startAmount: BigInt(nft.amount), endAmount: BigInt(nft.amount) }],
    consideration: [{ itemType: currency.itemType, token: currency.itemType === ITEM.NATIVE ? ZERO : currency.token, identifierOrCriteria: 0n, startAmount: price, endAmount: price, recipient: offerer }],
    orderType: ORDER.FULL_OPEN, startTime: BigInt(startTime), endTime: BigInt(endTime), zoneHash: ZERO32, salt: BigInt(salt), conduitKey: ZERO32,
    totalOriginalConsiderationItems: 1n,
  };
}

/// The parameters of an offer (a bid): `price` of the ERC20 `token` for
/// `nft`, delivered to the offerer.
export function offerParams({ offerer, nft, token, price, startTime, endTime, salt }) {
  return {
    offerer, zone: ZERO,
    offer: [{ itemType: ITEM.ERC20, token, identifierOrCriteria: 0n, startAmount: price, endAmount: price }],
    consideration: [{ itemType: nft.itemType, token: nft.token, identifierOrCriteria: BigInt(nft.id), startAmount: BigInt(nft.amount), endAmount: BigInt(nft.amount), recipient: offerer }],
    orderType: ORDER.FULL_OPEN, startTime: BigInt(startTime), endTime: BigInt(endTime), zoneHash: ZERO32, salt: BigInt(salt), conduitKey: ZERO32,
    totalOriginalConsiderationItems: 1n,
  };
}

/// OrderComponents (for cancel and getOrderHash): the parameters with the
/// offerer's counter in place of totalOriginalConsiderationItems.
export function components(params, counter) {
  const { totalOriginalConsiderationItems, ...rest } = params;
  return { ...rest, counter: BigInt(counter) };
}

/// Seaport's amount of an item at time `now` (linear between start and end
/// amount over [startTime, endTime]); consideration items round up, offer
/// items down, as in AmountDeriver.
export function amountAt(item, startTime, endTime, now, roundUp) {
  const s = BigInt(item.startAmount), e = BigInt(item.endAmount);
  if (s === e) return s;
  const duration = BigInt(endTime) - BigInt(startTime);
  let elapsed = BigInt(now) - BigInt(startTime);
  if (elapsed < 0n) elapsed = 0n;
  if (elapsed > duration) elapsed = duration;
  const total = s * (duration - elapsed) + e * elapsed;
  return roundUp ? (total + duration - 1n) / duration : total / duration;
}

/// What an order is, for the marketplace:
/// - listing: one NFT offered, paid in one currency to the offerer;
/// - offer: one ERC20 amount offered for one NFT delivered to the offerer;
/// - other: anything else (shown in activity, not traded here).
/// Returns { kind, nft: { itemType, token, id, amount }, currency: { itemType, token }, price(now) }.
export function classify(p) {
  const money = (items) => items.length > 0 && items.every((i) => isMoney(i.itemType) && i.itemType === items[0].itemType && lc(i.token) === lc(items[0].token) && i.identifierOrCriteria === 0n);
  const nftOf = (i) => ({ itemType: i.itemType, token: i.token, id: i.identifierOrCriteria, amount: i.startAmount });
  if (p.orderType !== ORDER.CONTRACT && p.offer.length === 1 && isNft(p.offer[0].itemType) && p.offer[0].startAmount === p.offer[0].endAmount
    && money(p.consideration) && lc(p.consideration[0].recipient) === lc(p.offerer)) {
    const c = p.consideration[0];
    return {
      kind: "listing", nft: nftOf(p.offer[0]), currency: { itemType: c.itemType, token: c.token },
      price: (now) => p.consideration.reduce((s, i) => s + amountAt(i, p.startTime, p.endTime, now, true), 0n),
      // What the seller receives (the first item; the rest are fees to others).
      proceeds: (now) => amountAt(c, p.startTime, p.endTime, now, true),
    };
  }
  if (p.orderType !== ORDER.CONTRACT && p.offer.length === 1 && p.offer[0].itemType === ITEM.ERC20 && p.consideration.length >= 1
    && isNft(p.consideration[0].itemType) && lc(p.consideration[0].recipient) === lc(p.offerer) && p.consideration[0].startAmount === p.consideration[0].endAmount
    && p.consideration.slice(1).every((i) => i.itemType === ITEM.ERC20 && lc(i.token) === lc(p.offer[0].token))) {
    const o = p.offer[0];
    return {
      kind: "offer", nft: nftOf(p.consideration[0]), currency: { itemType: ITEM.ERC20, token: o.token },
      price: (now) => amountAt(o, p.startTime, p.endTime, now, false),
      // What the NFT holder receives: the offer less the fee items it pays to others.
      proceeds: (now) => amountAt(o, p.startTime, p.endTime, now, false) - p.consideration.slice(1).reduce((s, i) => s + amountAt(i, p.startTime, p.endTime, now, true), 0n),
    };
  }
  return { kind: "other", nft: null, currency: null, price: () => 0n, proceeds: () => 0n };
}

/// The native value a fulfiller sends: the NATIVE consideration at `now`.
export function nativeValue(p, now) {
  return p.consideration.filter((i) => i.itemType === ITEM.NATIVE).reduce((s, i) => s + amountAt(i, p.startTime, p.endTime, now, true), 0n);
}

/// BasicOrderParameters of a listing fulfillBasicOrder accepts, or null.
/// Seaport's conditions: one NFT offered at a fixed amount (1 for ERC721),
/// consideration items all of the first item's currency at fixed amounts,
/// the first paid to the offerer, an open order (FULL_OPEN or PARTIAL_OPEN),
/// and no consideration items added after signing.
export function basicParams(p) {
  if (p.orderType !== ORDER.FULL_OPEN && p.orderType !== ORDER.PARTIAL_OPEN) return null;
  if (p.offer.length !== 1 || p.consideration.length < 1) return null;
  if (BigInt(p.totalOriginalConsiderationItems) !== BigInt(p.consideration.length)) return null;
  const o = p.offer[0], c = p.consideration[0];
  if (!isNft(o.itemType) || o.startAmount !== o.endAmount) return null;
  if (o.itemType === ITEM.ERC721 && o.startAmount !== 1n) return null;
  if (!isMoney(c.itemType) || lc(c.recipient) !== lc(p.offerer)) return null;
  for (const i of p.consideration) {
    if (i.itemType !== c.itemType || lc(i.token) !== lc(c.token) || i.identifierOrCriteria !== 0n || i.startAmount !== i.endAmount) return null;
  }
  // BasicOrderRouteType: ETH_TO_ERC721 0, ETH_TO_ERC1155 1, ERC20_TO_ERC721 2, ERC20_TO_ERC1155 3.
  const route = (c.itemType === ITEM.NATIVE ? 0 : 2) + (o.itemType === ITEM.ERC1155 ? 1 : 0);
  return {
    considerationToken: c.itemType === ITEM.NATIVE ? ZERO : c.token, considerationIdentifier: 0n, considerationAmount: c.startAmount,
    offerer: p.offerer, zone: p.zone, offerToken: o.token, offerIdentifier: o.identifierOrCriteria, offerAmount: o.startAmount,
    basicOrderType: p.orderType + 4 * route, startTime: p.startTime, endTime: p.endTime, zoneHash: p.zoneHash, salt: p.salt,
    offererConduitKey: p.conduitKey, fulfillerConduitKey: ZERO32,
    totalOriginalAdditionalRecipients: BigInt(p.consideration.length - 1),
    additionalRecipients: p.consideration.slice(1).map((i) => ({ amount: i.startAmount, recipient: i.recipient })),
    signature: "0x",
  };
}

/// The state of a validated order:
/// - cancelled / filled / expired / upcoming / stale (the offerer's counter
///   moved after it was validated, so its hash no longer matches) / active.
/// `status` is getOrderStatus's answer (or null when not read).
export function orderState({ params, status, now, counterMoved }) {
  if (status && status.isCancelled) return "cancelled";
  if (status && status.totalSize > 0n && status.totalFilled >= status.totalSize) return "filled";
  if (counterMoved) return "stale";
  if (status && !status.isValidated && status.totalSize === 0n) return "unvalidated";
  if (BigInt(now) >= BigInt(params.endTime)) return "expired";
  if (BigInt(now) < BigInt(params.startTime)) return "upcoming";
  return "active";
}

/// A random 256-bit salt.
export function randomSalt() {
  const b = new Uint8Array(32);
  crypto.getRandomValues(b);
  return BigInt("0x" + [...b].map((x) => x.toString(16).padStart(2, "0")).join(""));
}

/// What an OrderFulfilled log says happened: the NFT that moved, the money
/// paid for it, seller and buyer. From the spent (offer) and received
/// (consideration) items: when the NFT was offered, the offerer sold it to
/// the recipient; when it was in the consideration, the recipient (the
/// fulfiller) sold it to the offerer.
export function saleOf({ offerer, recipient, offer, consideration }) {
  const spent = [...offer].map((i) => ({ itemType: Number(i.itemType), token: i.token, id: BigInt(i.identifier), amount: BigInt(i.amount) }));
  const recv = [...consideration].map((i) => ({ itemType: Number(i.itemType), token: i.token, id: BigInt(i.identifier), amount: BigInt(i.amount), recipient: i.recipient }));
  const inOffer = spent.find((i) => isNft(i.itemType));
  const inCons = recv.find((i) => isNft(i.itemType));
  const nft = inOffer || inCons || null;
  const money = (inOffer ? recv : spent).filter((i) => isMoney(i.itemType));
  const currency = money.length ? { itemType: money[0].itemType, token: money[0].token } : null;
  const price = money.filter((i) => currency && i.itemType === currency.itemType && lc(i.token) === lc(currency.token)).reduce((s, i) => s + i.amount, 0n);
  return { nft, currency, price, seller: inOffer ? offerer : recipient, buyer: inOffer ? recipient : offerer, accepted: !inOffer && !!inCons };
}
