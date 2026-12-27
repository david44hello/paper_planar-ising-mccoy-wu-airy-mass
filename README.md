# McCoy and Wu's (1978) Leading Airy Law Holds for the Lightest Particle in the Ordered Planar Ising Scaling Limit

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/JWDXX.CGRMH  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25679270  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25643381

## Abstract

In 1978 McCoy and Wu predicted that turning on a weak magnetic field u > 0 in the ordered phase of the planar Ising scaling limit (β = βc + 1/R, h = u R^(-15/8), R → ∞) confines pairs of domain walls by a linear string tension 2 M₀ u, breaking the zero-field two-wall cut at μ = 2κ = 8 into a tower of stable meson states whose masses follow the zeros -zₙ of the Airy function: mₙ(u) = μ + λₙ u^(2/3) + o(u^(2/3)) as u ↓ 0, where λₙ = zₙ (2 M₀)^(2/3) κ^(-1/3) and M₀ = (8√2)^(1/8). The matching upper bounds mₙ(u) ≤ μ + (λₙ + o(1)) u^(2/3) were proved in a companion paper (doi:10.5281/zenodo.25630120). Here we prove the matching lower bound for the lightest particle mass, m(u) ≥ μ + (λ₁ - o(1)) u^(2/3) as u ↓ 0, establishing the exact leading McCoy–Wu Airy asymptotic m(u) = μ + λ₁ u^(2/3) + o(u^(2/3)). The proof avoids any perturbative expansion around u = 0 in infinite volume by combining four nonperturbative ingredients uniform in the lattice scale R: (1) an exact free-fermion and Bogoliubov–Wick analysis of the narrow-strip transfer matrix giving the sharp Airy lower bound on strips of width up to W_max = u^(-5/4) ≫ u^(-1/3); (2) an exact wall-pinning estimate bounding the cost of inserting plus boundary conditions around a 2D_W-padded tile tube; (3) an exterior-square (Λ²) zigzag-tube transfer-matrix bound with exact tensor-product spectral gaps, an entrywise FKG denominator lower bound, and a multi-leg Edwards–Sokal/Newman seam estimate; and (4) a two-family tile-animal decomposition at a three-scale hierarchy L₀ = u^(-9/8) ≪ T₀ = u^(-7/6) ≪ W_max = u^(-5/4) whose large-animal family is eliminated by a global GHS small-pocket area bound together with Z₂-cocycle gauge decoupling and uniform single-wall dual random-current decay.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_planar-ising-mccoy-wu-airy-mass/tree/main/lean

## Contents

- `paper/planar_ising_mccoy_wu_airy_mass_v2.pdf`: the paper (v2, 42 pages).
- `paper/planar_ising_mccoy_wu_airy_mass_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_planar-ising-mccoy-wu-airy-mass/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_planar-ising-mccoy-wu-airy-mass/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 00:32:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981618** (`2026-12-26 00:45:07 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_planar-ising-mccoy-wu-airy-mass/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_planar-ising-mccoy-wu-airy-mass/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 08:30:39 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981817** (`2026-12-27 08:51:47 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
