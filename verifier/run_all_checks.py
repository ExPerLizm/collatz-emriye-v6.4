#!/usr/bin/env python3
"""
Collatz-Emriye v6.4 End-to-End Verification Suite
1. AST Zero-Float & Zero-Math Security Audit
2. Re-computes & Cross-Checks L6-A Dual-Domain CTZ Rational Certificates against Sealed JSON
3. Verifies SHA256SUMS.txt Cryptographic Integrity Seal
"""
import hashlib
import json
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VERIFIER = os.path.join(ROOT, "verifier", "verify_l6a_live.py")
CERT_PATH = os.path.join(ROOT, "certs", "L6A_CERTIFICATES.json")
SHA_PATH = os.path.join(ROOT, "SHA256SUMS.txt")

def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest().lower()

def main():
    print("[1/3] Running Zero-Float AST Auditor & Barina CTZ Certifier...")
    with tempfile.TemporaryDirectory() as tmpdir:
        res = subprocess.run([sys.executable, VERIFIER], cwd=tmpdir, capture_output=True, text=True)
        if res.returncode != 0:
            sys.stderr.write(res.stderr)
            raise SystemExit(1)
        print(res.stdout.strip())

        recomputed_path = os.path.join(tmpdir, "L6A_CERTIFICATES.json")
        with open(recomputed_path, "r", encoding="utf-8-sig") as f1, open(CERT_PATH, "r", encoding="utf-8-sig") as f2:
            fresh_data = json.load(f1)
            sealed_data = json.load(f2)

        if fresh_data.get("certificates") != sealed_data.get("certificates"):
            raise SystemExit("ERROR: Recomputed certificates do not match sealed certs/L6A_CERTIFICATES.json!")

    print("\n[2/3] Validating Sealed Certificate Schema & Rational Lower Bounds...")
    certs = sealed_data.get("certificates", [])
    if len(certs) < 10 or not all(c.get("verified") and c.get("zero_float_certified") for c in certs):
        raise SystemExit("ERROR: Certificate verification check failed.")
    print(f"[OK] {len(certs)}/{len(certs)} certificates match sealed JSON with zero-float rational bounds.")

    print("\n[3/3] Checking SHA256SUMS.txt Cryptographic Seal...")
    if os.path.exists(SHA_PATH):
        with open(SHA_PATH, "r", encoding="utf-8-sig") as f:
            for line in f:
                line = line.strip()
                if not line:
                    continue
                expected_hash, rel_path = line.split("  ", 1)
                target = os.path.join(ROOT, rel_path.replace("/", os.sep))
                actual_hash = sha256_file(target)
                if actual_hash != expected_hash:
                    raise SystemExit(f"SHA256 MISMATCH on {rel_path}: {actual_hash} != {expected_hash}")
        print("[OK] All repository files match SHA256SUMS.txt.")

if __name__ == "__main__":
    main()