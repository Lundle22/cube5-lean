#!/usr/bin/env bash
set -euo pipefail
# Every job must see the exact v1.0.0 proof tree.
test "$(git rev-parse HEAD:proof)" = "8af9c610715e7df5da45269cc880e8b5736fd590"
mkdir -p "$RUNNER_TEMP/lean"
curl --fail --location --retry 4 -o "$RUNNER_TEMP/lean.tar.zst" https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst
tar --zstd -xf "$RUNNER_TEMP/lean.tar.zst" -C "$RUNNER_TEMP/lean" --strip-components=1
echo "$RUNNER_TEMP/lean/bin" >> "$GITHUB_PATH"
"$RUNNER_TEMP/lean/bin/lean" --version
df -h .
free -h
cat /sys/fs/cgroup/memory.max || true
