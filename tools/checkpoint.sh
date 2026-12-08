#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p checkpoints
archive=$(mktemp --suffix=.tgz "checkpoints/$(date -u +%Y%m%dT%H%M%SZ)-XXXXXX")
tar --exclude='./.git' --exclude='./.local' --exclude='./god1.tex' \
  --exclude='./readings' --exclude='./checkpoints' --exclude='*/build' \
  --exclude='./build' --exclude='*/__pycache__' -czf "$archive" .
gzip -t "$archive"
sha256sum "$archive"
