# Supplementary checks for maximum locally irregular graphs

Bowen Zuo and Xiaojuan Luo, East China University of Science and Technology. The original 49 Lean modules are unchanged. This snapshot adds 26 modules on numerical profiles, attainment, indexing, isomorphisms, counting and operation bounds. The main claim remains P29.Profiles.extended_result in Supplement.lean. Manuscript.lean also gives recovery_and_count, which returns a witness criterion and the count for the same parameters. The deletion optimum and the cut argument are due to Ethan Z. Y. Luo, arXiv:2612.33060v1. The earlier paper and its code remain at the repository root. The digests in S/reference.json identify the manuscript checked with this supplement. That manuscript is separate from the earlier paper.

## Reproduce the check

Use the reference environment for a byte comparison. It uses Linux aarch64, Lean 4.33.1, Python 3.12.3, GNU time and the nine Git revisions in S/lean/lake-manifest.json. Build the dependencies outside S. The script checks the tool binaries, package revisions and compiled direct dependencies against the reference installation. A mismatch can reflect a different build environment and must be resolved before comparing records.

From this directory, set PKGS to the absolute path of the external package directory and BIN to the toolchain bin directory. Choose a fresh output directory outside S.

    (cd S && sha256sum -c SHA256SUMS)
    bash S/rebuild.sh ./fresh-output "$PKGS" "$BIN"

The script builds each of the 75 modules in dependency order with one Lean thread and replays each module with leanchecker. Inventory.lean is a separate reader for the declaration types and axiom dependencies. Inspect fresh-output/run.json, modules.tsv and clean/inventory.jsonl. The Python examples exercise the implementation separately. Use the default interpreter settings without -O or -OO. In simultaneous_map the small case checks a pairing directly. The three-table case selects a common bit and checks the map with an assertion. Optimisation can suppress that assertion. The Lean results concern the mathematical operations and their bounds. They do not certify the Python runtime.

Bowen Zuo provided the ideas, decisions and methods. Xiaojuan Luo supervised the research direction. OpenAI GPT tools assisted with the arguments, code and verification. Codex also assisted with proof development, examples and documentation. The repository's Apache 2.0 licence applies to the original software.
