// ABIs of the governance contracts (registry/governance: OpenZeppelin 5.1
// Governor and TimelockController, TokenStreams) and of the owner functions
// a proposal calls (Morpho Blue, Uniswap v4 PoolManager, ERC20), plus the
// decoder that turns a proposal's (target, value, calldata) into text.

import { Interface, getAddress } from "ethers";
import { fmt, short, group, duration } from "./common.js";

export const STATES = ["Pending", "Active", "Canceled", "Defeated", "Succeeded", "Queued", "Expired", "Executed"];
export const SUPPORT = ["Against", "For", "Abstain"];

export const GOVERNOR_ABI = [
  "function name() view returns (string)",
  "function token() view returns (address)",
  "function timelock() view returns (address)",
  "function clock() view returns (uint48)",
  "function CLOCK_MODE() view returns (string)",
  "function votingDelay() view returns (uint256)",
  "function votingPeriod() view returns (uint256)",
  "function proposalThreshold() view returns (uint256)",
  "function quorumNumerator() view returns (uint256)",
  "function quorumDenominator() view returns (uint256)",
  "function quorum(uint256 timepoint) view returns (uint256)",
  "function state(uint256 proposalId) view returns (uint8)",
  "function proposalSnapshot(uint256 proposalId) view returns (uint256)",
  "function proposalDeadline(uint256 proposalId) view returns (uint256)",
  "function proposalEta(uint256 proposalId) view returns (uint256)",
  "function proposalProposer(uint256 proposalId) view returns (address)",
  "function proposalVotes(uint256 proposalId) view returns (uint256 againstVotes, uint256 forVotes, uint256 abstainVotes)",
  "function hasVoted(uint256 proposalId, address account) view returns (bool)",
  "function propose(address[] targets, uint256[] values, bytes[] calldatas, string description) returns (uint256)",
  "function castVote(uint256 proposalId, uint8 support) returns (uint256)",
  "function castVoteWithReason(uint256 proposalId, uint8 support, string reason) returns (uint256)",
  "function queue(address[] targets, uint256[] values, bytes[] calldatas, bytes32 descriptionHash) returns (uint256)",
  "function execute(address[] targets, uint256[] values, bytes[] calldatas, bytes32 descriptionHash) payable returns (uint256)",
  "function cancel(address[] targets, uint256[] values, bytes[] calldatas, bytes32 descriptionHash) returns (uint256)",
  "function setVotingDelay(uint48 newVotingDelay)",
  "function setVotingPeriod(uint32 newVotingPeriod)",
  "function setProposalThreshold(uint256 newProposalThreshold)",
  "function updateQuorumNumerator(uint256 newQuorumNumerator)",
  "event ProposalCreated(uint256 proposalId, address proposer, address[] targets, uint256[] values, string[] signatures, bytes[] calldatas, uint256 voteStart, uint256 voteEnd, string description)",
  "event ProposalQueued(uint256 proposalId, uint256 etaSeconds)",
  "event ProposalExecuted(uint256 proposalId)",
  "event ProposalCanceled(uint256 proposalId)",
  "event VoteCast(address indexed voter, uint256 proposalId, uint8 support, uint256 weight, string reason)",
  "error GovernorInsufficientProposerVotes(address proposer, uint256 votes, uint256 threshold)",
  "error GovernorUnexpectedProposalState(uint256 proposalId, uint8 current, bytes32 expectedStates)",
  "error GovernorAlreadyCastVote(address voter)",
  "error GovernorNonexistentProposal(uint256 proposalId)",
  "error GovernorOnlyProposer(address account)",
  "error GovernorRestrictedProposer(address proposer)",
  "error GovernorInvalidProposalLength(uint256 targets, uint256 calldatas, uint256 values)",
  "error GovernorInvalidVoteType()",
  "error GovernorNotQueuedProposal(uint256 proposalId)",
  "error ERC5805FutureLookup(uint256 timepoint, uint48 clock)",
  "error TimelockUnexpectedOperationState(bytes32 operationId, bytes32 expectedStates)",
  "error TimelockInsufficientDelay(uint256 delay, uint256 minDelay)",
  "error TimelockUnauthorizedCaller(address caller)",
  "error FailedCall()",
];

export const TIMELOCK_ABI = [
  "function getMinDelay() view returns (uint256)",
  "function updateDelay(uint256 newDelay)",
  "function grantRole(bytes32 role, address account)",
  "function revokeRole(bytes32 role, address account)",
];

export const VOTES_ABI = ["function VSTRK() view returns (address)", "function CLOCK_MODE() view returns (string)"];

const MP = "(address loanToken, address collateralToken, address oracle, address irm, uint256 lltv)";
export const MORPHO_OWNER_ABI = [
  "function owner() view returns (address)",
  "function feeRecipient() view returns (address)",
  "function isLltvEnabled(uint256 lltv) view returns (bool)",
  "function isIrmEnabled(address irm) view returns (bool)",
  `function idToMarketParams(bytes32 id) view returns ${MP}`,
  "function position(bytes32 id, address user) view returns (uint256 supplyShares, uint128 borrowShares, uint128 collateral)",
  "function market(bytes32 id) view returns (uint128 totalSupplyAssets, uint128 totalSupplyShares, uint128 totalBorrowAssets, uint128 totalBorrowShares, uint128 lastUpdate, uint128 fee)",
  "function setOwner(address newOwner)",
  "function enableIrm(address irm)",
  "function enableLltv(uint256 lltv)",
  `function setFee(${MP} marketParams, uint256 newFee)`,
  "function setFeeRecipient(address newFeeRecipient)",
  `event CreateMarket(bytes32 indexed id, ${MP} marketParams)`,
];

export const POOL_MANAGER_OWNER_ABI = [
  "function owner() view returns (address)",
  "function protocolFeeController() view returns (address)",
  "function protocolFeesAccrued(address currency) view returns (uint256)",
  "function setProtocolFeeController(address controller)",
  "function transferOwnership(address newOwner)",
];

const STREAM = "(address payer, address recipient, address token, uint128 ratePerSecond, uint64 start, uint64 stop, uint256 withdrawn)";
export const STREAMS_ABI = [
  "function create(address recipient, address token, uint128 ratePerSecond, uint64 duration) returns (uint256 id)",
  `function streams(uint256 id) view returns (${STREAM})`,
  "function count() view returns (uint256)",
  "function streamed(uint256 id) view returns (uint256)",
  "function withdrawable(uint256 id) view returns (uint256)",
  "function withdraw(uint256 id) returns (uint256 amount)",
  "function cancel(uint256 id) returns (uint256 refunded)",
  "event StreamCreated(uint256 indexed id, address indexed payer, address indexed recipient, address token, uint256 ratePerSecond, uint64 start, uint64 stop)",
  "event Withdrawn(uint256 indexed id, address indexed recipient, uint256 amount)",
  "event Cancelled(uint256 indexed id, uint256 refunded, uint256 accrued)",
  "error BadStream()",
  "error NoStream(uint256 id)",
  "error NotRecipient(uint256 id)",
  "error NotPayer(uint256 id)",
  "error Ended(uint256 id)",
];

export const TOKEN_ABI = [
  "function approve(address spender, uint256 amount) returns (bool)",
  "function transfer(address to, uint256 amount) returns (bool)",
];

/// Every revert the app may see, for errText.
export const ALL_ERRORS = new Interface([...GOVERNOR_ABI, ...STREAMS_ABI].filter((s) => s.startsWith("error")));

const E18 = 10n ** 18n;
export const pct = (wad, max = 4) => `${fmt(BigInt(wad) * 100n, 18, max)}%`;

/// The known contracts of a page: lowercased EVM address -> { name, kind, iface }.
export function knownTargets(g) {
  const m = new Map();
  const add = (evm, name, kind, abi) => { if (evm) m.set(evm.toLowerCase(), { evm: getAddress(evm), name, kind, iface: new Interface(abi) }); };
  add(g.morpho, "Morpho Blue", "morpho", MORPHO_OWNER_ABI);
  add(g.poolManager, "Uniswap v4 PoolManager", "poolManager", POOL_MANAGER_OWNER_ABI);
  add(g.streams, "TokenStreams", "streams", STREAMS_ABI);
  add(g.timelock, "Timelock", "timelock", TIMELOCK_ABI);
  add(g.governor, "Governor", "governor", GOVERNOR_ABI);
  for (const t of g.tokens || []) add(t.address, t.symbol, "token", TOKEN_ABI);
  // The protocol directory's contracts (build.py protocol_cfg): their names, the read an
  // "Accept protocol" action calls, and the fee recipient setters.
  for (const p of g.protocols || []) {
    for (const c of p.contracts || []) {
      if (!c.evm || m.has(c.evm.toLowerCase())) continue;
      const fee = (p.fees || []).find((f) => f.slug === c.slug);
      add(c.evm, c.name, "protocol", [...(c.noop ? [`function ${c.noop} view`] : []), ...(fee ? [`function ${fee.fn}`] : [])]);
    }
  }
  return m;
}

/// The 4-byte calldata of a no-argument read, as an "Accept protocol" action sends it.
export const isRead = (p) => p && p.fragment && p.fragment.inputs.length === 0 && (p.fragment.constant || p.name === "owner");

const FALLBACK = [
  ["morpho", new Interface(MORPHO_OWNER_ABI)], ["poolManager", new Interface(POOL_MANAGER_OWNER_ABI)], ["streams", new Interface(STREAMS_ABI)],
  ["timelock", new Interface(TIMELOCK_ABI)], ["governor", new Interface(GOVERNOR_ABI)], ["token", new Interface(TOKEN_ABI)],
];

/// One proposal action as text: { target, targetName, fn, args: [[name, text]], note, raw, value }.
/// tokens: lowercased address -> { symbol, decimals } (the page's known tokens).
export function decodeAction(known, tokens, target, value, data, ctx = {}) {
  const t = known.get(target.toLowerCase());
  let parsed = null, kind = t ? t.kind : null;
  if (t) parsed = safeParse(t.iface, data);
  if (!parsed) {
    for (const [k, iface] of FALLBACK) {
      parsed = safeParse(iface, data);
      if (parsed) { kind = k; break; }
    }
  }
  const tok = tokens.get(target.toLowerCase());
  const out = { target: getAddress(target), targetName: t ? t.name : tok ? tok.symbol : null, value: BigInt(value), raw: data, fn: null, args: [], note: null };
  if (!parsed) return out;
  out.fn = parsed.signature;
  out.name = parsed.name;
  const names = parsed.fragment.inputs.map((i) => i.name || i.type);
  out.args = parsed.args.map((a, i) => [names[i], argText(a, parsed.fragment.inputs[i])]);
  out.note = annotate(kind, parsed, tok, tokens, { ...ctx, targetName: out.targetName || short(out.target) });
  return out;
}

function safeParse(iface, data) {
  try {
    return iface.parseTransaction({ data });
  } catch (e) {
    return null;
  }
}

function argText(v, p) {
  if (p.baseType === "tuple") return "(" + p.components.map((c, i) => `${c.name}: ${argText(v[i], c)}`).join(", ") + ")";
  if (p.baseType === "array") return "[" + [...v].map((x) => argText(x, p.arrayChildren)).join(", ") + "]";
  if (typeof v === "bigint") return v.toString();
  return String(v);
}

function amountOf(tokens, token, v) {
  const t = tokens.get(String(token).toLowerCase());
  return t ? `${fmt(v, t.decimals)} ${t.symbol}` : `${group(v)} base units`;
}

/// A one-line reading of what the call does.
function annotate(kind, p, tok, tokens, ctx) {
  const a = p.args;
  switch (p.name) {
    case "enableLltv": return `Allow Morpho Blue markets with a liquidation LTV of ${pct(a[0])}.`;
    case "enableIrm": return `Allow Morpho Blue markets with the interest rate model ${short(a[0])}.`;
    case "setFee": {
      const m = ctx.marketName ? ctx.marketName(a[0]) : null;
      return `Set the protocol fee of the Morpho Blue market ${m || ""} to ${pct(a[1], 2)} of interest.`.replace("  ", " ");
    }
    case "setFeeRecipient": return kind === "morpho" ? `Send Morpho Blue protocol fees to ${short(a[0])}.` : `Send the fees of ${ctx.targetName} to ${short(a[0])}.`;
    case "setOwner": return `Make ${short(a[0])} the owner of Morpho Blue.`;
    case "setProtocolFeeController": return `Make ${short(a[0])} the PoolManager's protocol fee controller (it may then set protocol fees on pools).`;
    case "transferOwnership": return `Make ${short(a[0])} the owner of the PoolManager.`;
    case "approve": return tok ? `Allow ${ctx.nameOf ? ctx.nameOf(a[0]) : short(a[0])} to take up to ${fmt(a[1], tok.decimals)} ${tok.symbol} from the timelock.` : null;
    case "transfer": return tok ? `Pay ${fmt(a[1], tok.decimals)} ${tok.symbol} from the timelock to ${short(a[0])}.` : null;
    case "create": {
      if (kind !== "streams") return null;
      const rate = a[2], dur = a[3];
      return `Stream ${amountOf(tokens, a[1], rate * dur)} to ${short(a[0])} over ${duration(dur)} (${amountOf(tokens, a[1], rate * 86400n)} per day), paid by the timelock.`;
    }
    case "cancel": return kind === "streams" ? `Stop stream #${a[0]}: the part not yet streamed goes back to the timelock; the recipient keeps what has accrued.` : null;
    case "updateDelay": return `Set the timelock delay to ${duration(a[0])}.`;
    case "setVotingDelay": return `Set the voting delay to ${duration(a[0])}.`;
    case "setVotingPeriod": return `Set the voting period to ${duration(a[0])}.`;
    case "setProposalThreshold": return `Require ${fmt(a[0], 18)} votes to make a proposal.`;
    case "updateQuorumNumerator": return `Set the quorum to ${a[0]}% of the vSTRK supply.`;
    default:
      // "Accept protocol": a read that changes nothing; the target links the proposal to the protocol.
      if (isRead(p)) return `Read ${p.name}() of ${ctx.targetName}: changes nothing; records this contract as the proposal's protocol.`;
      return null;
  }
}

export { E18 };
