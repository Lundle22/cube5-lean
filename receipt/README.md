# Verify the publication time

[FreeTSA](https://freetsa.org/freetsa.html) signed a timestamp for the SHA-256 digest of [publication.txt](publication.txt) on December 16, 2026 at 12:13:42.775 UTC. This record binds the GitHub account name, source revision, theorem name, and checksum of the original ZIP together. The signing service received a digest and a random nonce.

The timestamp is evidence that the record existed by that time. GitHub identifies who released the archive. Neither establishes who discovered the result first. To check the mathematics, [build the proof in Lean](../README.md#reproduce-the-check).

## Check the signature

Run these commands in this directory using OpenSSL. Download the public root independently and compare the displayed SHA-256 certificate fingerprint with [FreeTSA's published root fingerprint](https://freetsa.org/freetsa.html) before trusting it.

```sh
curl -fsSL https://freetsa.org/files/cacert.pem -o cacert.pem
openssl x509 -in cacert.pem -noout -fingerprint -sha256
```

The root certificate fingerprint used for this check was

```text
A6:37:9E:7C:EC:C0:5F:AA:3C:BF:07:60:13:D7:45:E3:27:BB:BA:A3:8C:0B:9A:F2:24:69:D4:70:1D:18:AA:BC
```

```sh
openssl ts -verify -in publication.tsr -data publication.txt -CAfile cacert.pem
openssl ts -verify -in publication.tsr -queryfile publication.tsq -CAfile cacert.pem
openssl ts -reply -in publication.tsr -text
```

Both checks should print `Verification: OK`. The first verifies the exact bytes of the text. The second also checks the original request nonce. The last command displays the time and serial number. Preserve the original line endings.

## Match the ZIP to the record

Download [Cube5-Lean-Solved.zip](https://github.com/Lundle22/cube5-lean/releases/download/v1.0.0/Cube5-Lean-Solved.zip). Compare the output of `openssl dgst -sha256 Cube5-Lean-Solved.zip` with the last line of the verified record. The same hash appears in [GitHub's release metadata](https://api.github.com/repos/Lundle22/cube5-lean/releases/484742148).
