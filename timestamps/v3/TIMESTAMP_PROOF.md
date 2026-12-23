# Cryptographic Timestamp Proof — paper_lopez-2002-2025-cmc-graph-thresholds (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_lopez-2002-2025-cmc-graph-thresholds (v3)`
- **Proof Package Generated:** `2026-12-23 03:27:18 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `10034b751d4d53e72913c58b62a944a9e7dbf4a953f133ff6719ab71199982ed`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:27:12 UTC** (signed by DigiCert, serial `0xD3AED95EF190657D053923D4455C1377`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:27 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_lopezs_2002_2025_sharp_threshold_problem_for_cmc_graphs_v3_frozen.pdf` | 761,045 | `62a13773d6984359c8e8a829c5c8a5b4d717cd65f350696c0d331ae7cfc9145e` |
| `Goel_lopezs_2002_2025_sharp_threshold_problem_for_cmc_graphs_v3.tex` | 140,075 | `24be4e8c1ec3e17170367246a91e4c47325cac5877dbb6804a2baa60b55ebf6d` |
| `Goel_lopezs_2002_2025_sharp_threshold_problem_for_cmc_graphs_v3_source.zip` | 40,806 | `4f1cc33b2cbd7db2f1251262c7bfe2263b504ad0e29a924c6d730e112d66195f` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `10034b751d4d53e72913c58b62a944a9e7dbf4a953f133ff6719ab71199982ed`) at **`2026-12-23 03:27:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_lopezs_2002_2025_sharp_threshold_problem_for_cmc_graphs_v3_frozen.pdf.tsr` certifies `Goel_lopezs_2002_2025_sharp_threshold_problem_for_cmc_graphs_v3_frozen.pdf` (SHA-256 `62a13773d6984359c8e8a829c5c8a5b4d717cd65f350696c0d331ae7cfc9145e`) at **`2026-12-23 03:27:12 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `10034b751d4d53e72913c58b62a944a9e7dbf4a953f133ff6719ab71199982ed`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:27 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_lopezs_2002_2025_sharp_threshold_problem_for_cmc_graphs_v3_frozen.pdf.ots` certifies `Goel_lopezs_2002_2025_sharp_threshold_problem_for_cmc_graphs_v3_frozen.pdf` (SHA-256 `62a13773d6984359c8e8a829c5c8a5b4d717cd65f350696c0d331ae7cfc9145e`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:27 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25550612
- **GitHub:** https://github.com/david44hello/paper_lopez-2002-2025-cmc-graph-thresholds/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25550612`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_lopez-2002-2025-cmc-graph-thresholds/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_lopez-2002-2025-cmc-graph-thresholds`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_lopez-2002-2025-cmc-graph-thresholds (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_lopezs_2002_2025_sharp_threshold_problem_for_cmc_graphs_v3_frozen.pdf` and `Goel_lopezs_2002_2025_sharp_threshold_problem_for_cmc_graphs_v3_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
