//! Starknet's declare-time class limits, each measured the way the
//! sequencer measures it (starkware-libs/sequencer, main at 690cc6a,
//! 2026-12-07; the Sepolia and mainnet overlays override none of them):
//!
//! - `apollo_gateway` stateless validator, `validate_class_length`:
//!   `contract_class.sierra_program.len() > max_contract_bytecode_size`
//!   (81,920, chain_params) and
//!   `serde_json::to_string(&contract_class).len() > max_contract_class_object_size`
//!   (4,089,446), where `contract_class` is `starknet_api::state::SierraContractClass`
//!   `{sierra_program, contract_class_version, entry_points_by_type, abi}`:
//!   compact JSON, felts as `0x` hex, no debug info, the ABI as one string.
//! - `apollo_compile_to_casm`: `starknet-sierra-compile --add-pythonic-hints
//!   --max-bytecode-size 81920` (CASM bytecode felts), 5 GiB, 60 s CPU.
//! - `apollo_class_manager` `validate_class_length`: the compiled class
//!   `ContractClass::V1((CasmContractClass, SierraVersion))` as compact JSON
//!   (`{"V1":[<casm with pythonic_hints>,"<version>"]}`) against
//!   `max_compiled_contract_class_object_size` (4,089,446).
//! - `apollo_http_server` (the gateway's `add_transaction`): the declare's
//!   gzip+base64 `sierra_program` decompresses to at most
//!   `max_sierra_program_size` (4 MiB) bytes of JSON (`[\"0x..\",...]`).
//!
//! [`measure`] computes each of these from a class's Sierra and CASM JSON,
//! and [`Sizes::over`] names every limit a class exceeds under a [`Budget`].

use anyhow::{Context, Result};
use cairo_lang_casm::hints::PythonicHint;
use cairo_lang_starknet_classes::casm_contract_class::CasmContractClass;

/// One declare-time limit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limit {
    /// The sequencer's config name.
    pub name: &'static str,
    /// What is counted, for messages.
    pub what: &'static str,
    pub max: usize,
}

/// Sierra felts (`max_contract_bytecode_size`).
pub const SIERRA_FELTS: Limit = Limit { name: "max_contract_bytecode_size", what: "Sierra felts", max: 81_920 };
/// Compact JSON bytes of the declared Sierra class (`max_contract_class_object_size`).
pub const CLASS_OBJECT_BYTES: Limit =
    Limit { name: "max_contract_class_object_size", what: "bytes of Sierra class JSON", max: 4_089_446 };
/// CASM bytecode felts (`max_bytecode_size`, the Sierra compiler's `--max-bytecode-size`).
pub const CASM_FELTS: Limit = Limit { name: "max_bytecode_size", what: "CASM felts", max: 81_920 };
/// Compact JSON bytes of the compiled class with pythonic hints
/// (`max_compiled_contract_class_object_size`).
pub const COMPILED_OBJECT_BYTES: Limit =
    Limit { name: "max_compiled_contract_class_object_size", what: "bytes of compiled class JSON", max: 4_089_446 };
/// Decompressed bytes of the declare's `sierra_program` (`max_sierra_program_size`).
pub const SIERRA_PROGRAM_BYTES: Limit =
    Limit { name: "max_sierra_program_size", what: "bytes of sierra_program JSON", max: 4 * 1024 * 1024 };

/// Every limit, in the order the sequencer checks them.
pub const LIMITS: [Limit; 5] = [SIERRA_PROGRAM_BYTES, SIERRA_FELTS, CLASS_OBJECT_BYTES, CASM_FELTS, COMPILED_OBJECT_BYTES];

/// Fraction of each byte limit `hyperdrive build` fills at most: 3% of room
/// for the sequencer's compiler and serializer versions, whose output
/// (pythonic hints, ABI re-serialization) can differ from ours. The felt
/// limits are exact: the Sierra felts are what is sent, and the CASM felts
/// are kept at the limit as before (classes up to 79,547 CASM felts have
/// declared on Sepolia).
pub const MARGIN: f64 = 0.97;

/// How full `hyperdrive build` lets a class be.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Budget {
    /// Fraction of each byte limit ([`MARGIN`]).
    pub margin: f64,
    /// A tighter cap on [`CLASS_OBJECT_BYTES`] (`[split] max_class_bytes`).
    pub max_class_bytes: Option<usize>,
}

impl Default for Budget {
    fn default() -> Self {
        Budget { margin: MARGIN, max_class_bytes: None }
    }
}

impl Budget {
    /// The most of `l`'s measure a class may have.
    pub fn cap(&self, l: &Limit) -> usize {
        let c = if is_bytes(l) { (l.max as f64 * self.margin) as usize } else { l.max };
        match self.max_class_bytes {
            Some(m) if *l == CLASS_OBJECT_BYTES => c.min(m),
            _ => c,
        }
    }
}

/// A class measured against [`LIMITS`] (same order).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Sizes {
    pub sierra_program_bytes: usize,
    pub sierra_felts: usize,
    pub class_object_bytes: usize,
    pub casm_felts: usize,
    pub compiled_object_bytes: usize,
}

impl Sizes {
    pub fn values(&self) -> [usize; 5] {
        [self.sierra_program_bytes, self.sierra_felts, self.class_object_bytes, self.casm_felts, self.compiled_object_bytes]
    }

    /// The class's size in CASM felts, scaled up when another limit is
    /// fuller under `b`: `casm_felts` itself when CASM is the fullest, and
    /// over [`CASM_FELTS`]`.max` exactly when the class is over a cap. Lets
    /// the splitter, which sizes classes in CASM felts, aim below whichever
    /// limit binds.
    pub fn equivalent_casm(&self, b: &Budget) -> usize {
        let casm = CASM_FELTS.max as f64;
        LIMITS
            .iter()
            .zip(self.values())
            .map(|(l, v)| if *l == CASM_FELTS { v } else { (v as f64 * casm / b.cap(l) as f64).ceil() as usize })
            .max()
            .unwrap_or(0)
    }

    /// The limits this class is over under `b`: (limit, measure, cap).
    pub fn over(&self, b: &Budget) -> Vec<(Limit, usize, usize)> {
        LIMITS.iter().zip(self.values()).map(|(l, v)| (*l, v, b.cap(l))).filter(|(_, v, c)| v > c).collect()
    }

    /// Whether the class is under every cap of `b`.
    pub fn fits(&self, b: &Budget) -> bool {
        self.over(b).is_empty()
    }

    /// "82000 CASM felts > 81920 (max_bytecode_size)" for each limit
    /// [`Self::over`] reports, "" when none.
    pub fn describe_over(&self, b: &Budget) -> String {
        self.over(b)
            .iter()
            .map(|(l, v, c)| {
                if *c == l.max {
                    format!("{v} {} > {c} ({})", l.what, l.name)
                } else {
                    format!("{v} {} > {c} ({} {} with margin)", l.what, l.name, l.max)
                }
            })
            .collect::<Vec<_>>()
            .join(", ")
    }
}

/// Whether a limit counts serialized bytes (whose exact value depends on the
/// sequencer's compiler and serializer versions) rather than felts.
pub fn is_bytes(l: &Limit) -> bool {
    *l == CLASS_OBJECT_BYTES || *l == COMPILED_OBJECT_BYTES || *l == SIERRA_PROGRAM_BYTES
}

/// [`measure`] with the ABI the class file carries (`abi`: a string, or
/// JSON that a declare sends compact), or `abi` when given.
pub fn measure_class(sierra_json: &str, casm_json: &str, abi: Option<&str>) -> Result<Sizes> {
    let abi = match abi {
        Some(a) => a.to_string(),
        None => {
            let v: serde_json::Value = serde_json::from_str(sierra_json).context("contract class JSON")?;
            match v.get("abi") {
                Some(serde_json::Value::String(s)) => s.clone(),
                Some(a) => serde_json::to_string(a)?,
                None => "[]".to_string(),
            }
        }
    };
    measure(sierra_json, &abi, casm_json)
}

/// Measure a class: `sierra_json` is the contract class JSON (as Scarb or
/// `hyperdrive build` writes it; debug info and pretty printing are left
/// out), `abi` the ABI string it is declared with, `casm_json` its compiled
/// class (with or without pythonic hints).
pub fn measure(sierra_json: &str, abi: &str, casm_json: &str) -> Result<Sizes> {
    let v: serde_json::Value = serde_json::from_str(sierra_json).context("contract class JSON")?;
    let program = v.get("sierra_program").context("contract class has no sierra_program")?;
    let sierra_felts = program.as_array().map(|a| a.len()).unwrap_or(0);
    let sierra_program_bytes = serde_json::to_string(program)?.len();
    let class = serde_json::json!({
        "sierra_program": program,
        "contract_class_version": v.get("contract_class_version").cloned().unwrap_or(serde_json::json!("0.1.0")),
        "entry_points_by_type": entry_points(v.get("entry_points_by_type")),
        "abi": abi,
    });
    let class_object_bytes = serde_json::to_string(&class)?.len();
    let mut casm: CasmContractClass = serde_json::from_str(casm_json).context("compiled class JSON")?;
    let casm_felts = casm.bytecode.len();
    if casm.pythonic_hints.is_none() {
        casm.pythonic_hints =
            Some(casm.hints.iter().map(|(pc, hs)| (*pc, hs.iter().map(|h| h.get_pythonic_hint()).collect())).collect());
    }
    let version = sierra_version(program).unwrap_or_else(|| casm.compiler_version.clone());
    let compiled = serde_json::json!({ "V1": [serde_json::to_value(&casm)?, version] });
    let compiled_object_bytes = serde_json::to_string(&compiled)?.len();
    Ok(Sizes { sierra_program_bytes, sierra_felts, class_object_bytes, casm_felts, compiled_object_bytes })
}

/// `starknet_api`'s `EntryPointByType`: `{CONSTRUCTOR, EXTERNAL, L1_HANDLER}`
/// of `{function_idx, selector}`.
fn entry_points(v: Option<&serde_json::Value>) -> serde_json::Value {
    let list = |k: &str| -> serde_json::Value {
        let items = v.and_then(|v| v.get(k)).and_then(|a| a.as_array()).cloned().unwrap_or_default();
        serde_json::Value::Array(
            items
                .into_iter()
                .map(|e| serde_json::json!({ "function_idx": e.get("function_idx").cloned().unwrap_or_default(), "selector": e.get("selector").cloned().unwrap_or_default() }))
                .collect(),
        )
    };
    serde_json::json!({ "CONSTRUCTOR": list("CONSTRUCTOR"), "EXTERNAL": list("EXTERNAL"), "L1_HANDLER": list("L1_HANDLER") })
}

/// The Sierra version in a program's first three felts, as `semver` prints it.
fn sierra_version(program: &serde_json::Value) -> Option<String> {
    let a = program.as_array()?;
    let n = |i: usize| a.get(i)?.as_str().and_then(|s| u64::from_str_radix(s.trim_start_matches("0x"), 16).ok());
    Some(format!("{}.{}.{}", n(0)?, n(1)?, n(2)?))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sizes(casm_felts: usize, class_object_bytes: usize) -> Sizes {
        Sizes { casm_felts, class_object_bytes, sierra_felts: 1, sierra_program_bytes: 1, compiled_object_bytes: 1 }
    }

    const EXACT: Budget = Budget { margin: 1.0, max_class_bytes: None };

    #[test]
    fn over_names_each_limit_hit() {
        assert!(sizes(81_920, 4_089_446).fits(&EXACT));
        // The margin applies to byte limits only.
        assert!(!sizes(81_920, 4_089_446).fits(&Budget::default()));
        assert!(sizes(81_920, 3_966_762).fits(&Budget::default()));
        assert!(!sizes(81_920, 3_966_763).fits(&Budget::default()));
        let s = sizes(81_921, 4_089_447);
        let over: Vec<&str> = s.over(&EXACT).iter().map(|(l, _, _)| l.name).collect();
        assert_eq!(over, ["max_contract_class_object_size", "max_bytecode_size"]);
        let d = s.describe_over(&EXACT);
        assert!(d.contains("81921 CASM felts > 81920 (max_bytecode_size)"), "{d}");
        assert!(s.describe_over(&Budget::default()).contains("with margin"));
        // A tighter class cap.
        let capped = Budget { max_class_bytes: Some(3_000_000), ..Budget::default() };
        assert!(!sizes(1, 3_000_001).fits(&capped));
        assert!(sizes(1, 3_000_000).fits(&capped));
    }

    #[test]
    fn equivalent_casm_is_casm_unless_another_limit_binds() {
        let b = Budget::default();
        // CASM the fullest: unchanged, whatever its value.
        for casm in [20_653, 69_079, 81_920, 90_000] {
            assert_eq!(sizes(casm, 1_000_000).equivalent_casm(&b), casm);
        }
        // Bytes the fullest: over the CASM limit exactly when over the byte cap.
        let cap = b.cap(&CLASS_OBJECT_BYTES);
        assert_eq!(sizes(1_000, cap).equivalent_casm(&b), CASM_FELTS.max);
        assert!(sizes(1_000, cap + 1).equivalent_casm(&b) > CASM_FELTS.max);
        assert!(sizes(1_000, cap - 1).equivalent_casm(&b) <= CASM_FELTS.max);
        // Half the byte cap and 30,000 CASM felts: 40,960 equivalent felts.
        assert_eq!(sizes(30_000, cap / 2).equivalent_casm(&b), 40_960);
    }

    #[test]
    fn measures_a_tiny_class() {
        let sierra = r#"{"sierra_program":["0x1","0x7","0x0","0xabc"],"sierra_program_debug_info":{"x":1},
            "contract_class_version":"0.1.0","entry_points_by_type":{"EXTERNAL":[{"selector":"0x12","function_idx":0}],"L1_HANDLER":[],"CONSTRUCTOR":[]},"abi":[]}"#;
        let casm = r#"{"prime":"0x800000000000011000000000000000000000000000000000000000000000001","compiler_version":"2.22.0",
            "bytecode":["0x1","0x2"],"hints":[],"entry_points_by_type":{"EXTERNAL":[],"L1_HANDLER":[],"CONSTRUCTOR":[]}}"#;
        let s = measure(sierra, "[]", casm).unwrap();
        assert_eq!(s.sierra_felts, 4);
        assert_eq!(s.casm_felts, 2);
        assert_eq!(s.sierra_program_bytes, r#"["0x1","0x7","0x0","0xabc"]"#.len());
        let expect = r#"{"sierra_program":["0x1","0x7","0x0","0xabc"],"contract_class_version":"0.1.0","entry_points_by_type":{"CONSTRUCTOR":[],"EXTERNAL":[{"function_idx":0,"selector":"0x12"}],"L1_HANDLER":[]},"abi":"[]"}"#;
        assert_eq!(s.class_object_bytes, expect.len());
        // Pythonic hints are added (empty here) and the version is the program's.
        let compiled = r#"{"V1":[{"prime":"0x800000000000011000000000000000000000000000000000000000000000001","compiler_version":"2.22.0","bytecode":["0x1","0x2"],"hints":[],"pythonic_hints":[],"entry_points_by_type":{"EXTERNAL":[],"L1_HANDLER":[],"CONSTRUCTOR":[]}},"1.7.0"]}"#;
        assert_eq!(s.compiled_object_bytes, compiled.len());
    }
}
