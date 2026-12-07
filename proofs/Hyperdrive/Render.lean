import Hyperdrive.PrinterProgram

/-!
# Names and text

The surface semantics (`Surface.lean`) names variables by `Ident`; the Cairo
compiler sees their text. `Ident.text` is the Rust printer's mangling
(`lower.rs` `escape`, `mangle_var`, `fresh`): Yul variable `x` is
`v_<escape x>` with `_` -> `__`, `.` -> `_d`, `$` -> `_s`; fresh names are
`t<n>`, `sw<n>`, `stop<n>`; user function `f` is `f_<escape f>`.

- `text_injective`: distinct identifiers have distinct text, so a Cairo
  program that resolves names by their text behaves as the `Ident` one.
- `text_not_reserved`, `fn_not_reserved`: no identifier or function name is
  a Cairo keyword or a name the emitted module already binds (`ctx`, `rt`,
  `Ctx`, `Halt`, `Ok`, `Err`, `main`, ...).

`renderFun` / `renderMain` print surface code as the exact text
`Lowerer::function` and `lower_object_with` write; the differential test
compares them (`crates/hd-lower/tests/lean_diff.rs`).
-/

namespace Hyperdrive.Surface

/-! ## Mangling -/

def escC : Char → List Char
  | '_' => ['_', '_']
  | '.' => ['_', 'd']
  | '$' => ['_', 's']
  | c => [c]

def escape : List Char → List Char
  | [] => []
  | c :: cs => escC c ++ escape cs

def unescape : List Char → List Char
  | '_' :: '_' :: r => '_' :: unescape r
  | '_' :: 'd' :: r => '.' :: unescape r
  | '_' :: 's' :: r => '$' :: unescape r
  | c :: r => c :: unescape r
  | [] => []

theorem unescape_escape : ∀ l : List Char, unescape (escape l) = l
  | [] => rfl
  | c :: cs => by
    have ih := unescape_escape cs
    by_cases h1 : c = '_'
    · subst h1; simp [escape, escC, unescape, ih]
    by_cases h2 : c = '.'
    · subst h2; simp [escape, escC, unescape, ih]
    by_cases h3 : c = '$'
    · subst h3; simp [escape, escC, unescape, ih]
    have he : escC c = [c] := by unfold escC; split <;> simp_all
    simp only [escape, he, List.singleton_append]
    unfold unescape
    split <;> simp_all

theorem escape_injective {a b : List Char} (h : escape a = escape b) : a = b := by
  rw [← unescape_escape a, ← unescape_escape b, h]

/-- Decimal digits (`format!("{n}")`). -/
def digitsOf (n : Nat) : List Char :=
  if n < 10 then [Nat.digitChar n] else digitsOf (n / 10) ++ [Nat.digitChar (n % 10)]

def digitVal (c : Char) : Nat := c.toNat - 48

def valD (l : List Char) : Nat := l.foldl (fun a c => a * 10 + digitVal c) 0

theorem digitVal_digitChar : ∀ d < 10, digitVal (Nat.digitChar d) = d := by decide

theorem isDigit_digitChar : ∀ d < 10, (Nat.digitChar d).isDigit = true := by decide

theorem valD_digitsOf (n : Nat) : valD (digitsOf n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold digitsOf
    split
    · simp [valD, digitVal_digitChar n ‹_›]
    · have h1 := ih (n / 10) (by omega)
      simp only [valD, List.foldl_append, List.foldl_cons, List.foldl_nil] at h1 ⊢
      rw [h1, digitVal_digitChar _ (Nat.mod_lt _ (by omega))]
      omega

theorem digitsOf_injective {a b : Nat} (h : digitsOf a = digitsOf b) : a = b := by
  rw [← valD_digitsOf a, ← valD_digitsOf b, h]

theorem digitsOf_digits (n : Nat) : ∀ c ∈ digitsOf n, c.isDigit = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold digitsOf
    split
    · intro c hc; simp at hc; subst hc; exact isDigit_digitChar n ‹_›
    · intro c hc
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact ih (n / 10) (by omega) c hc
      · exact isDigit_digitChar _ (Nat.mod_lt _ (by omega))

theorem digitsOf_ne_nil (n : Nat) : digitsOf n ≠ [] := by
  unfold digitsOf; split <;> simp

/-- The characters of an identifier. -/
def Ident.chars : Ident → List Char
  | .v x => 'v' :: '_' :: escape x.toList
  | .t n => 't' :: digitsOf n
  | .sw n => 's' :: 'w' :: digitsOf n
  | .stop n => 's' :: 't' :: 'o' :: 'p' :: digitsOf n

def Ident.text (i : Ident) : String := String.ofList i.chars

/-- `mangle_fn`. -/
def fnChars (f : Name) : List Char := 'f' :: '_' :: escape f.toList

def fnText (f : Name) : String := String.ofList (fnChars f)

theorem digit_not_letter {c : Char} (h : c.isDigit = true) (l : Char) (hl : l.isDigit = false) : c ≠ l := by
  intro e; subst e; simp_all

theorem head_digit {n : Nat} {c : Char} {r : List Char} (h : digitsOf n = c :: r) : c.isDigit = true :=
  digitsOf_digits n c (by rw [h]; simp)

theorem chars_injective {a b : Ident} (h : a.chars = b.chars) : a = b := by
  cases a <;> cases b <;> simp only [Ident.chars, List.cons.injEq] at h
  all_goals first
    | (obtain ⟨_, _, h⟩ := h; rw [escape_injective h |> String.toList_inj.mp])
    | (rw [digitsOf_injective h])
    | (obtain ⟨_, h⟩ := h; rw [digitsOf_injective h])
    | (obtain ⟨_, _, _, h⟩ := h; rw [digitsOf_injective h])
    | simp_all
    | skip
  all_goals exact digitsOf_injective h

theorem text_injective {a b : Ident} (h : a.text = b.text) : a = b := by
  apply chars_injective
  have := congrArg String.toList h
  simpa [Ident.text] using this

theorem fnText_injective {f g : Name} (h : fnText f = fnText g) : f = g := by
  have := congrArg String.toList h
  simp only [fnText, fnChars, String.toList_ofList, List.cons.injEq, true_and] at this
  exact String.toList_inj.mp (escape_injective this)

/-! ## Reserved names -/

/-- Cairo keywords and the names the emitted module binds or uses. -/
def reserved : List String :=
  ["as", "break", "const", "continue", "else", "enum", "extern", "false", "fn", "if", "impl", "implicits",
   "let", "loop", "match", "mod", "mut", "nopanic", "of", "ref", "return", "struct", "trait", "true",
   "type", "use", "pub", "while", "for", "self", "Self", "super", "crate", "static", "macro", "in", "do",
   "dyn", "typeof", "try", "yield", "_",
   "ctx", "rt", "Ctx", "Halt", "Ok", "Err", "core", "array", "selector", "felt252", "u256", "u128", "u64",
   "u32", "u8", "bool", "Array", "Span", "Option", "Some", "None", "Result", "main", "outlined",
   "outline_class", "children", "args", "id", "r", "r0", "r1", "_r"]

/-- The shape of every printed name: `v_..`, `f_..`, `t<digit>..`,
`sw<digit>..`, `stop<digit>..`. -/
def shape : List Char → Bool
  | 'v' :: '_' :: _ => true
  | 'f' :: '_' :: _ => true
  | 't' :: d :: _ => d.isDigit
  | 's' :: 'w' :: d :: _ => d.isDigit
  | 's' :: 't' :: 'o' :: 'p' :: d :: _ => d.isDigit
  | _ => false

theorem reserved_shape : ∀ w ∈ reserved, shape w.toList = false := by decide

theorem shape_digits {pre : List Char} {n : Nat} (h : ∀ d r, shape (pre ++ d :: r) = d.isDigit) :
    shape (pre ++ digitsOf n) = true := by
  cases hd : digitsOf n with
  | nil => exact absurd hd (digitsOf_ne_nil n)
  | cons d r => rw [h d r]; exact head_digit hd

theorem chars_shape (i : Ident) : shape i.chars = true := by
  cases i with
  | v x => rfl
  | t n => exact shape_digits (pre := ['t']) (fun d r => rfl)
  | sw n => exact shape_digits (pre := ['s', 'w']) (fun d r => rfl)
  | stop n => exact shape_digits (pre := ['s', 't', 'o', 'p']) (fun d r => rfl)

/-- No printed variable is a keyword or a name the module binds. -/
theorem text_not_reserved (i : Ident) : i.text ∉ reserved := by
  intro h
  have := reserved_shape _ h
  simp [Ident.text, chars_shape] at this

/-- No printed function name is a keyword or a name the module binds. -/
theorem fn_not_reserved (f : Name) : fnText f ∉ reserved := by
  intro h
  have := reserved_shape _ h
  simp [fnText, fnChars, shape] at this

/-- Variables and functions never share a name. -/
theorem text_ne_fn (i : Ident) (f : Name) : i.text ≠ fnText f := by
  intro h
  have := congrArg String.toList h
  cases i <;> simp [Ident.text, fnText, Ident.chars, fnChars] at this

/-! ## Text (trusted, compared with the Rust printer) -/

/-- What rendering needs to know about the function being printed. -/
structure RC where
  user : Name → Bool
  mutated : Name → Bool
  rets : List Name
  inRes : Bool

def hexChars (v : Nat) : List Char := Nat.toDigits 16 v

/-- `lower.rs` `lit`. -/
def litT (v : Nat) : String :=
  if v < 2 ^ 32 then toString v ++ "_u256" else "0x" ++ String.ofList (hexChars v) ++ "_u256"

def atomT : Atom → String
  | .lit v => litT v
  | .var x => x.text

def joinC (l : List String) : String := ", ".intercalate l

def commaEach (l : List String) : String := String.join (l.map (", " ++ ·))

def pureOps : List String :=
  ["add", "sub", "mul", "div", "sdiv", "smod", "exp", "lt", "gt", "slt", "sgt", "eq", "and", "or", "xor",
   "byte", "shl", "shr", "sar", "signextend"]

/-- `Lowerer::call` for a builtin: lines written first, and the value
(empty for statement builtins). -/
def builtinT (f : Name) (as : List Atom) : List String × String :=
  let args := as.map atomT
  let a := fun (i : Nat) => atomT (as.getD i (.lit 0))
  let isLit := match as with | .lit _ :: _ => true | _ => false
  let ctxf := fun (g : String) => "rt::ctx::" ++ g ++ "(ref ctx" ++ commaEach args ++ ")"
  if f ∈ pureOps then ([], "rt::word::" ++ f ++ "(" ++ joinC args ++ ")")
  else if f = "mod" then ([], "rt::word::mod_(" ++ joinC args ++ ")")
  else if f ∈ ["not", "iszero", "clz", "addmod", "mulmod"] then ([], "rt::word::" ++ f ++ "(" ++ joinC args ++ ")")
  else if f = "pop" then (["let _ = " ++ a 0 ++ ";"], "")
  else if f = "mload" ∧ !isLit then ([], ctxf "mload_at")
  else if f = "mstore" ∧ !isLit then ([], ctxf "mstore_at")
  else if f ∈ ["mload", "calldataload", "mstore", "mstore8", "msize", "calldatasize", "returndatasize",
      "codesize", "mcopy", "calldatacopy", "codecopy", "returndatacopy", "keccak256", "callvalue"] then
    ([], ctxf f)
  else if f = "datacopy" then ([], ctxf "codecopy")
  else if f = "datasize" ∨ f = "dataoffset" then ([], "rt::ctx::" ++ f ++ "()")
  else if f = "memoryguard" then ([], "rt::ctx::memoryguard(" ++ a 0 ++ ")")
  else if f ∈ ["sload", "tload", "extcodesize", "balance", "selfbalance", "address", "origin", "timestamp",
      "number", "chainid", "coinbase", "gas", "blockhash"] then ([], "rt::env::" ++ f ++ "(" ++ joinC args ++ ")")
  else if f = "sstore" ∨ f = "tstore" then ([], "rt::env::" ++ f ++ "(ref ctx" ++ commaEach args ++ ")")
  else if f = "create" ∨ f = "create2" then ([], "rt::create::" ++ f ++ "(ref ctx" ++ commaEach args ++ ")")
  else if f ∈ ["delegatecall", "call", "staticcall"] then ([], "rt::call::" ++ f ++ "(ref ctx" ++ commaEach args ++ ")")
  else if f = "caller" then ([], "rt::env::caller(ref ctx)")
  else if f ∈ ["gaslimit", "basefee", "gasprice", "blobbasefee"] then ([], "rt::env::zero()")
  else if f = "blobhash" then (["let _ = " ++ a 0 ++ ";"], "rt::env::zero()")
  else if f ∈ ["log0", "log1", "log2", "log3", "log4"] then
    ([], "rt::env::log(ref ctx, " ++ a 0 ++ ", " ++ a 1 ++ ", array![" ++ joinC (args.drop 2) ++ "].span())")
  else if f = "return" then (["return Err(rt::ctx::halt_return(ref ctx, " ++ a 0 ++ ", " ++ a 1 ++ "));"], "")
  else if f = "revert" then (["rt::ctx::revert(ref ctx, " ++ a 0 ++ ", " ++ a 1 ++ ");"], "")
  else if f = "selfdestruct" then (["rt::env::selfdestruct(ref ctx, " ++ a 0 ++ ");", "return Err(Halt::Stop);"], "")
  else if f = "stop" then (["return Err(Halt::Stop);"], "")
  else if f = "invalid" then (["rt::ctx::invalid();"], "")
  else ([], "<unsupported " ++ f ++ ">")

def rhsT (rc : RC) : Rhs → List String × String
  | .atom a => ([], atomT a)
  | .call f as q =>
      if rc.user f then ([], fnText f ++ "(ref ctx" ++ commaEach (as.map atomT) ++ (if q then ")?" else ")"))
      else builtinT f as

def opT (op : Name) : String := if op = "lt" then "<" else if op = "gt" then ">" else "=="

def condT (rc : RC) : Cond → List String × String
  | .nz r => let x := rhsT rc r; (x.1, "!rt::word::is_zero(" ++ x.2 ++ ")")
  | .isz a => ([], "rt::word::is_zero(" ++ atomT a ++ ")")
  | .cmp op a b => ([], "(" ++ atomT a ++ " " ++ opT op ++ " " ++ atomT b ++ ")")
  | .neg c => let x := condT rc c; (x.1, "!" ++ x.2)

def okRet (rc : RC) : String :=
  let v := match rc.rets with
    | [] => "()"
    | [r] => (Ident.v r).text
    | rs => "(" ++ joinC (rs.map fun r => (Ident.v r).text) ++ ")"
  if rc.inRes then "Ok(" ++ v ++ ")" else v

def mutT (rc : RC) : Ident → String
  | .v y => if rc.mutated y then "mut " else ""
  | _ => ""

def pad (ind : Nat) (s : String) : String := String.join (List.replicate ind "    ") ++ s

mutual
partial def renderS (rc : RC) (ind : Nat) : SStmt → List String
  | .block ss => [pad ind "{"] ++ renderL rc (ind + 1) ss ++ [pad ind "}"]
  | .seq ss => renderL rc ind ss
  | .let_ xs r =>
    let x := rhsT rc r
    let lhs := match xs with
      | [v] => mutT rc v ++ v.text
      | _ => "(" ++ joinC (xs.map fun v => mutT rc v ++ v.text) ++ ")"
    x.1.map (pad ind) ++ [pad ind ("let " ++ lhs ++ " = " ++ x.2 ++ ";")]
  | .zero v => [pad ind ("let " ++ mutT rc v ++ v.text ++ ": u256 = 0;")]
  | .set v r => let x := rhsT rc r; x.1.map (pad ind) ++ [pad ind (v.text ++ " = " ++ x.2 ++ ";")]
  | .exec r => let x := rhsT rc r; x.1.map (pad ind) ++ (if x.2 = "" then [] else [pad ind (x.2 ++ ";")])
  | .ifc c t => let x := condT rc c; x.1.map (pad ind) ++ [pad ind ("if " ++ x.2 ++ " {")] ++ body rc (ind + 1) t ++ [pad ind "}"]
  | .brkUnless c => let x := condT rc c; x.1.map (pad ind) ++ [pad ind ("if !(" ++ x.2 ++ ") { break; }")]
  | .ifEq v k t e => [pad ind ("if " ++ v.text ++ " == " ++ litT k ++ " {")] ++ body rc (ind + 1) t ++ elseT rc ind e
  | .loop b => [pad ind "loop {"] ++ body rc (ind + 1) b ++ [pad ind "};"]
  | .vloop v b => [pad ind ("let " ++ v.text ++ ": bool = loop {")] ++ body rc (ind + 1) b ++ [pad ind "};"]
  | .ifStop v => [pad ind ("if " ++ v.text ++ " { break; }")]
  | .brk => [pad ind "break;"]
  | .cont => [pad ind "continue;"]
  | .brkv b => [pad ind ("break " ++ toString b ++ ";")]
  | .ret => let ok := okRet rc; [pad ind (if ok = "()" then "return;" else "return " ++ ok ++ ";")]
partial def renderL (rc : RC) (ind : Nat) : List SStmt → List String
  | [] => []
  | s :: ss => renderS rc ind s ++ renderL rc ind ss
/-- A body in braces the enclosing statement prints. -/
partial def body (rc : RC) (ind : Nat) : List SStmt → List String
  | [.block ss] => renderL rc ind ss
  | [.seq ss] => renderL rc ind ss
  | l => renderL rc ind l
partial def elseT (rc : RC) (ind : Nat) : List SStmt → List String
  | [.ifEq v k t e] => [pad ind ("} else if " ++ v.text ++ " == " ++ litT k ++ " {")] ++ body rc (ind + 1) t ++ elseT rc ind e
  | [.block []] => [pad ind "}"]
  | e => [pad ind "} else {"] ++ body rc (ind + 1) e ++ [pad ind "}"]
end

def lines (l : List String) : String := String.join (l.map (· ++ "\n"))

/-! ## Programs as the printer sees them -/

-- Variables assigned after their declaration (`assigned_vars`).
mutual
def assignedS : Stmt → List Name
  | .block ss => assignedL ss
  | .assign xs _ => xs
  | .if_ _ b => assignedL b
  | .switch _ cs d => assignedCases cs ++ (match d with | none => [] | some b => assignedL b)
  | .for_ i _ p b => assignedL i ++ assignedL p ++ assignedL b
  | _ => []
def assignedL : List Stmt → List Name
  | [] => []
  | s :: ss => assignedS s ++ assignedL ss
def assignedCases : List (Word × List Stmt) → List Name
  | [] => []
  | (_, b) :: cs => assignedL b ++ assignedCases cs
end

-- Names called anywhere (`halts.rs` `calls_in_block`).
mutual
def callsE : Expr → List Name
  | .call f args => f :: callsEs args
  | _ => []
def callsEs : List Expr → List Name
  | [] => []
  | e :: es => callsE e ++ callsEs es
end

mutual
def callsS : Stmt → List Name
  | .block ss => callsL ss
  | .letv _ (some e) => callsE e
  | .assign _ e => callsE e
  | .expr e => callsE e
  | .if_ c b => callsE c ++ callsL b
  | .switch e cs d => callsE e ++ callsCases cs ++ (match d with | none => [] | some b => callsL b)
  | .for_ i c p b => callsL i ++ callsE c ++ callsL p ++ callsL b
  | _ => []
def callsL : List Stmt → List Name
  | [] => []
  | s :: ss => callsS s ++ callsL ss
def callsCases : List (Word × List Stmt) → List Name
  | [] => []
  | (_, b) :: cs => callsL b ++ callsCases cs
end

def successHalt (f : Name) : Bool := f == "return" || f == "stop" || f == "selfdestruct"

/-- `halts::result_functions`: the least set closed under "calls a success
halt or a member". -/
def resultFns (fns : List (Name × FunDef)) : List Name :=
  let step := fun (set : List Name) =>
    fns.filterMap fun (f, fd) =>
      if set.contains f || (callsL fd.body).any (fun c => successHalt c || set.contains c) then some f else none
  (List.range (fns.length + 1)).foldl (fun s _ => step s) []

/-- The printer's configuration for a program. -/
def cfgOf (fns : List (Name × FunDef)) : Cfg :=
  let res := resultFns fns
  { user := fun f => fns.any (·.1 == f), q := fun f => res.contains f || successHalt f }

def renderFun (fns : List (Name × FunDef)) (name : Name) (fd : FunDef) : String :=
  let C := cfgOf fns
  let inRes := (resultFns fns).contains name
  let mutated := assignedL fd.body
  let rc : RC := { user := C.user, mutated := fun x => mutated.contains x, rets := fd.rets, inRes }
  let rt := match fd.rets with | [] => "()" | [_] => "u256" | rs => "(" ++ joinC (rs.map fun _ => "u256") ++ ")"
  let params := commaEach (fd.params.map fun p => mutT rc (.v p) ++ (Ident.v p).text ++ ": u256")
  let sig := "pub fn " ++ fnText name ++ "(ref ctx: Ctx" ++ params ++ ") -> " ++
    (if inRes then "Result<" ++ rt ++ ", Halt> {" else rt ++ " {")
  lines ([sig] ++ renderL rc 1 (printFun C fd) ++ [pad 1 (okRet rc), "}"])

def renderMain (fns : List (Name × FunDef)) (code : List Stmt) : String :=
  let C := cfgOf fns
  let mutated := assignedL code
  let rc : RC := { user := C.user, mutated := fun x => mutated.contains x, rets := [], inRes := true }
  lines (["pub fn main(ref ctx: Ctx) -> Result<(), Halt> {"] ++
    renderL rc 1 (printL C (lowerL false code) ⟨0, none, none⟩).1 ++ ["    Ok(())", "}"])

/-- `lower_object` without passes, stubs or outline entries. -/
def renderObject (fns : List (Name × FunDef)) (code : List Stmt) : String :=
  "use super::super::rt;\nuse super::super::rt::{Ctx, Halt};\n\n" ++
    String.join (fns.map fun (n, fd) => renderFun fns n fd ++ "\n") ++ renderMain fns code

end Hyperdrive.Surface
