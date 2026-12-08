#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p checkpoints
archive=$(mktemp --suffix=.tgz "checkpoints/$(date -u +%Y%m%dT%H%M%SZ)-XXXXXX")
tar --exclude='./build' --exclude='./checkpoints' --exclude='*/build' --exclude='*/__pycache__' -czf "$archive" .
gzip -t "$archive"
sha256sum "$archive"
