# Nessa Labs Research

Open-source research manuscripts, formal Lean 4 proofs, and reproducible computational verification suites from Nessa Labs.

## Research Areas

| Area | Directory | Description |
| :--- | :--- | :--- |
| **Mathematics & Complexity Theory** | [`maths/`](maths/) | Topological genus barriers for higher-order free probability on 3-XOR-SAT / 3-SAT, and multi-cut Hankel-rank lower bounds in the free projection algebra $\mathbb{C}[\mathbb{Z}_2^{*n}]$ via Ramanujan hypergraphs and partition rank. |

## Quick Verification

### 1. Lean 4.36.0 Formal Proofs (0 `sorry`s, 0 custom axioms)

```bash
cd maths/lean
lake clean && lake build && lake env lean AxiomAudit.lean
```

### 2. Reproducible Python Verification Suite

```bash
python3 maths/experiments/run_all.py
```

## License

All code, Lean 4 formalizations, and manuscripts in this repository are released under the [MIT License](LICENSE).
