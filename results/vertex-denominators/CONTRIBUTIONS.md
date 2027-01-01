# Contributions and limits

This record covers the extension of Bill Parker’s configurations and the checks in this directory. It makes no claim about priority or future authorship.

## Starting point

[Bill Parker’s paper](https://doi.org/10.5281/zenodo.25109600) gives the configurations for 9, 10 and 11 queens and poses Question 2. His [original Lean proofs](https://github.com/Mind37/queens-vertex-denominators/tree/908bbcfe158210450c9df74a4e85bd8ad8b0e47b/lean) supply the uniqueness lemmas used for 9 and 11. The bundled copies narrow the imports and retain the [MIT notice](lean/PARKER-LICENSE.txt). [A source check](check/check_sources.py) reconstructs the original files and verifies their Git identifiers. The ten-queen shortcut has a separate [elimination proof](lean/Direct.lean).

[Chaiken, Hanusa and Zaslavsky](https://doi.org/10.1016/j.disc.2019.111649) introduced the relevant conjectures and discussed Fibonacci growth. The extension here starts from an existing configuration whose denominator already exceeds the Fibonacci number.

## Work on the extension

**Gabriel Arellano** directed the search for checkable counterexamples, selected this question for further work and requested a simpler argument, attempts to disprove it, a search for prior results and a Lean formalization using Parker’s existing work. He set the requirements for checking how the written claims translate into Lean and authorized public review of this material.

**ChatGPT and AI agents** identified the corner construction, the stronger starting configuration and the shortcut from Table 3. They developed the proofs, derived the seven further cases for Conjecture 6.5, searched the literature and prepared the note, diagram, new Lean files and Python checks. They also ran the computations and proof checks.

## What was checked

Separate AI reviewers attempted to break the argument and compared the formal definitions with the source mathematics. One reviewer reconstructed the meaning of the target from its Lean specification without seeing the intended proof. A central test was whether the definition required the **least** denominator. For instance, 35 clears the all-zero configuration of nine queens and exceeds 34, but its least denominator is 1. The [proof record](PROOF-CHECK.md) lists the controls and the remaining mathematical bridges.

Lean checked the formal declarations locally. The [finite checks](logs/exact.txt) cover 69 configurations through order 32. The all-orders claims rely on the formal proofs. Separate AI reviews can share errors. Human responsibility here concerns the choice of checks, accurate disclosure of their limits and the handling of corrections. No human verification or understanding of the new mathematical arguments is claimed. Citing Parker’s work does not imply his review or endorsement of this extension.
