# Cryptographic Timestamp Proof — paper_quantum-codes-particle-loss (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_quantum-codes-particle-loss (v4)`
- **Proof Package Generated:** `2026-12-23 04:10:45 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `63c739251a5c75a433670b42fda67c15b036f94aee80f2e4a8475d298bd8c3cc`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 04:10:39 UTC** (signed by DigiCert, serial `0x102A5B49EC0B1F1AA380FC2826D722B2`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 04:10 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_particle_loss_v4_frozen.pdf` | 601,651 | `5f667dd3c0d686f342f6f5b68fc9ea2a7db1b2561cb0931ccf18008bf1ef2a9e` |
| `Goel_particle_loss_v4.tex` | 55,732 | `5c8fafb8e1aeb4bbf3ae8e7d4e3d14f26744026c664e41e2b9900ad3cddc7f89` |
| `Goel_particle_loss_v4_source.zip` | 20,927 | `09d59e6374fd4d91b07aabe1b0d611a3170fec7f772798bc7165a45d1f4a29f1` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `63c739251a5c75a433670b42fda67c15b036f94aee80f2e4a8475d298bd8c3cc`) at **`2026-12-23 04:10:39 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_particle_loss_v4_frozen.pdf.tsr` certifies `Goel_particle_loss_v4_frozen.pdf` (SHA-256 `5f667dd3c0d686f342f6f5b68fc9ea2a7db1b2561cb0931ccf18008bf1ef2a9e`) at **`2026-12-23 04:10:39 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `63c739251a5c75a433670b42fda67c15b036f94aee80f2e4a8475d298bd8c3cc`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_particle_loss_v4_frozen.pdf.ots` certifies `Goel_particle_loss_v4_frozen.pdf` (SHA-256 `5f667dd3c0d686f342f6f5b68fc9ea2a7db1b2561cb0931ccf18008bf1ef2a9e`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25531797
- **GitHub:** https://github.com/david44hello/paper_quantum-codes-particle-loss/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25531797`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_quantum-codes-particle-loss/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_quantum-codes-particle-loss`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_particle_loss_v4_frozen.pdf` and `Goel_particle_loss_v4_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
