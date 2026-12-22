# Appendix T.2

This is the two-claim comparison for the strict tail and growing-moment lower bounds on page 52. The [sandboxed report](report.json) records acceptance by Lean's default kernel. It used cached dependencies and a previously built project. The comparison includes no other claims.

The challenge, solution, configuration and audit below reproduce the separate comparison project. The library sources, toolchain and Lake files are byte-for-byte identical to the corresponding files at the root of this distribution. The local [manifest](SHA256SUMS) lists precisely the files used. From the root of a fresh extraction, run the following commands in Bash to reconstruct this project in an empty directory.

```bash
set -e
sha256sum --check --quiet SHA256SUMS
out=$(mktemp -d)
mkdir "$out/GaussianTilts"
cp lean-toolchain lakefile.toml lake-manifest.json "$out/"
cp verification/appendix/{Challenge.lean,Solution.lean,Audit.lean,comparator.json,SHA256SUMS} "$out/"
while read -r digest name; do
  case "$name" in GaussianTilts/*.lean) cp "$name" "$out/GaussianTilts/" ;; esac
done < verification/appendix/SHA256SUMS
cd "$out"
sha256sum --check --quiet SHA256SUMS
lake comparator --json > comparison.json
lake env lean Audit.lean
```
