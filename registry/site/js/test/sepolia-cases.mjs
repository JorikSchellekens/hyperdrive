// Live Sepolia contracts the EIP-1193 tests read (registry/state/sepolia.json),
// and the checks: run live by test/eip1193-live.mjs, replayed from recorded
// responses by test/eip1193.test.js.

import assert from "node:assert/strict";
import { Contract } from "ethers";

export const SEPOLIA = {
  chainId: "0x534e5f5345504f4c4941",
  registry: "0x048dfc8c13ed18b50fca662372b58c937b16deb9cec7e11aad8aa453092d44a1",
};

// The registry's deploying account 0x03d53ff2...6e736, as contracts see it (low 160 bits).
export const DEPLOYER = "0x0dbaaf49179b675dc6fb1a23aa13ae32f526e736";

export const ERC20 = [
  "function name() view returns (string)",
  "function symbol() view returns (string)",
  "function decimals() view returns (uint8)",
  "function totalSupply() view returns (uint256)",
  "function balanceOf(address) view returns (uint256)",
  "function transferFrom(address from, address to, uint256 amount) returns (bool)",
  "event Transfer(address indexed from, address indexed to, uint256 value)",
  "event Approval(address indexed owner, address indexed spender, uint256 value)",
];

export const TOKENS = [
  { slug: "ethena-usde", evm: "0x8f7504A261E55f7f125c5BDd70109c0738A7C0D8", name: "USDe", symbol: "USDe", holder: DEPLOYER },
  { slug: "ena", evm: "0x65d2E88fF6f68A069e79b821e9DA1AA534e9C440", name: "ENA", symbol: "ENA", holder: DEPLOYER },
  { slug: "wld", evm: "0xFc993366636f16f8c6165e5a93F9f1d3E3674764", name: "Worldcoin", symbol: "WLD", holder: DEPLOYER },
];

// ena: its deploy transaction (mints the supply: a Transfer from 0) and the blocks around it.
export const LOGS = {
  evm: "0x65d2E88fF6f68A069e79b821e9DA1AA534e9C440",
  deployTx: "0x0093e3a9df61c6b2b9de843fc83f965f710cb175fdf746c888810bb8a1d5b26b",
  fromBlock: 19263836,
  toBlock: 19263900,
};

/// Read-only checks through ethers v6 over the provider. `ok(text)` reports each.
export async function sepoliaChecks(provider, ok, log = console.log) {
  const net = await provider.getNetwork();
  assert.equal(net.chainId, BigInt(SEPOLIA.chainId));
  ok(`eth_chainId ${SEPOLIA.chainId} (SN_SEPOLIA)`);

  for (const t of TOKENS) {
    const c = new Contract(t.evm, ERC20, provider);
    const [name, symbol, decimals, supply, bal] = await Promise.all([c.name(), c.symbol(), c.decimals(), c.totalSupply(), c.balanceOf(t.holder)]);
    assert.equal(name, t.name);
    assert.equal(symbol, t.symbol);
    assert.equal(Number(decimals), 18);
    assert.equal(typeof supply, "bigint");
    log(`   ${t.slug}: ${name} (${symbol}) totalSupply ${supply} balanceOf(${t.holder}) ${bal}`);
    ok(`${t.slug}: name, symbol, decimals, totalSupply, balanceOf through ethers`);
  }

  const code = await provider.getCode(TOKENS[0].evm);
  assert.equal(code, "0x00");
  assert.equal(await provider.getCode("0x000000000000000000000000000000000000dEaD"), "0x");
  ok("eth_getCode: 0x00 for a registered contract, 0x otherwise");

  // A revert decoded by ethers: transferFrom without allowance.
  const c0 = new Contract(TOKENS[0].evm, ERC20, provider);
  await assert.rejects(c0.transferFrom.staticCall("0x0000000000000000000000000000000000000001", "0x0000000000000000000000000000000000000002", 1n), (e) => {
    assert.equal(e.code, "CALL_EXCEPTION");
    assert.ok(e.data && e.data.length >= 10, "revert data present");
    log(`   revert: ${e.shortMessage}`);
    return true;
  });
  ok("eth_call revert carries the EVM revert data (code 3)");

  const logs = await provider.getLogs({ address: LOGS.evm, fromBlock: LOGS.fromBlock, toBlock: LOGS.toBlock });
  const filtered = await new Contract(LOGS.evm, ERC20, provider).queryFilter("Transfer", LOGS.fromBlock, LOGS.toBlock);
  assert.ok(filtered.length >= 1 && filtered.every((l) => l.fragment.name === "Transfer"));
  log(`   queryFilter: ${filtered.length} Transfer logs`);
  ok("queryFilter(Transfer): topic filter through Starknet keys");
  assert.ok(logs.length >= 1);
  const ena = new Contract(LOGS.evm, ERC20, provider);
  const parsed = logs.map((l) => ena.interface.parseLog(l)).find((l) => l && l.name === "Transfer");
  assert.ok(parsed, "a Transfer log");
  assert.equal(parsed.args.from, "0x0000000000000000000000000000000000000000");
  log(`   ${logs.length} logs; Transfer(${parsed.args.from}, ${parsed.args.to}, ${parsed.args.value}) in block ${logs[0].blockNumber}`);
  ok("eth_getLogs maps Starknet events to EVM logs");

  const rc = await provider.getTransactionReceipt(LOGS.deployTx);
  assert.equal(rc.status, 1);
  assert.ok(rc.logs.length >= 1);
  assert.equal(rc.logs[0].address, LOGS.evm);
  ok(`eth_getTransactionReceipt of the deploy tx: status 1, ${rc.logs.length} logs from ${LOGS.evm}`);

  const tx = await provider.getTransaction(LOGS.deployTx);
  assert.equal(tx.hash, LOGS.deployTx);
  assert.equal(tx.from.toLowerCase(), DEPLOYER);
  assert.equal(tx.blockNumber, LOGS.fromBlock);
  ok(`eth_getTransactionByHash: from ${tx.from} (the account's low 160 bits), block ${tx.blockNumber}, nonce ${tx.nonce}`);

  const bn = await provider.getBlockNumber();
  assert.ok(bn > LOGS.toBlock);
  ok(`eth_blockNumber ${bn}`);
}
