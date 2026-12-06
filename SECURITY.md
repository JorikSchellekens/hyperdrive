# Security

hyperdrive compiles contracts that hold value, so a miscompilation is a
security issue: a compiled contract that behaves differently from the EVM in
a way `hyperdrive check` does not report.

Please report vulnerabilities privately through
[GitHub security advisories](https://github.com/JorikSchellekens/hyperdrive/security/advisories/new),
with a contract and the steps that show the problem.

What is proved, tested and trusted is listed in each build's
`ASSUMPTIONS.md` and in `SPEC.md`. hyperdrive has not been audited.
