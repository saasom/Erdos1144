# Third-party notices

The [Apache License 2.0](LICENSE) applies to this port. The base is Sigurd Høystad’s [Erdos1144 source snapshot](https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6). Its [source ledger](https://github.com/saasom/Erdos1144/blob/d0caf964b7c0a740cab8840d60c0b7b43097f1c6/verification/source-snapshot.sha256) identifies the precise earlier versions. The library has been trimmed and adapted to Lean 4.35.0 and Mathlib, with new proofs of the transfer and the conditioning and schedule estimates.

## Shared work on problem 520

The modules under `Erdos/Problem520/` come through that snapshot, including local extensions of Sigurd Høystad’s [Erdos520](https://github.com/saasom/Erdos520) development under Apache-2.0.

## Prime number theorem and sieve

The files under `Erdos/Problem520/External/PNT/` derive from [PrimeNumberTheoremAnd, v4.29.0](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/d7f9e2bfdcc7e34dfb9328b7494a6d424ff50c96), under Apache-2.0. The original [porting record](https://github.com/saasom/Erdos1144/blob/d0caf964b7c0a740cab8840d60c0b7b43097f1c6/Erdos/Problem520/External/PNT_PROVENANCE.md) documents the earlier changes. This version retains the copyright notice for Michael Stoll, removes the blueprint commands and adapts the relevant mathematical proofs. The earlier [LeanArchitect, v4.29.0](https://github.com/hanwenzhu/LeanArchitect/tree/719ea595bb100be70d0b53b01eca828862d9f860) blueprint infrastructure was also under Apache-2.0 and has been omitted.

[Erdos/Problem520/External/Sieve/AuxResults.lean](Erdos/Problem520/External/Sieve/AuxResults.lean) retains the 2023 copyright notice for Arend Mellendijk and is adapted under Apache-2.0. The [original notices](https://github.com/saasom/Erdos1144/blob/d0caf964b7c0a740cab8840d60c0b7b43097f1c6/THIRD_PARTY_NOTICES.md) also mention Brun–Titchmarsh. There is no separate Brun–Titchmarsh file in this release.

Lean, Mathlib and the packages in [lake-manifest.json](lake-manifest.json) retain their respective upstream licenses.
