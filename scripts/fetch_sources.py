#!/usr/bin/env python3
"""Fetch primary references into a local cache and a reproducible provenance ledger."""
import concurrent.futures
import hashlib
import gzip
import json
import re
import subprocess
import urllib.request
from datetime import datetime, timezone
from html.parser import HTMLParser
from pathlib import Path
from audit_data import RECORDS

ROOT = Path(__file__).resolve().parents[1]
CACHE = ROOT / '.research-cache'
DATA = ROOT / 'docs/vive/data'


class Text(HTMLParser):
    def __init__(self):
        super().__init__()
        self.parts = []
        self.skip = 0

    def handle_starttag(self, tag, attrs):
        if tag in ('script', 'style', 'noscript'):
            self.skip += 1

    def handle_endtag(self, tag):
        if tag in ('script', 'style', 'noscript') and self.skip:
            self.skip -= 1

    def handle_data(self, data):
        if not self.skip and data.strip():
            self.parts.append(data.strip())


def fetch(record):
    number, url = record['number'], record['url']
    path = CACHE / f'{number:03}.txt'
    meta_path = CACHE / f'{number:03}.json'
    if meta_path.exists():
        meta = json.loads(meta_path.read_text())
        if meta.get('url') == url and meta.get('status') == 'retrieved' and meta.get('text_characters', 0) >= 900 and path.exists():
            cached = path.read_text(errors='replace')
            corrupt = cached.count('\ufffd') + sum(ord(c) < 32 and c not in '\t\n\r\f' for c in cached)
            if corrupt <= max(30, int(len(cached) * 0.02)):
                return meta
    meta = dict(number=number, url=url, accessed_at=datetime.now(timezone.utc).isoformat())
    try:
        request = urllib.request.Request(url, headers={'User-Agent': 'Vive-research/0.1 (reference verification)'})
        with urllib.request.urlopen(request, timeout=20) as response:
            raw = response.read(8_000_000)
            meta.update(final_url=response.url, content_type=response.headers.get('Content-Type'),
                        sha256=hashlib.sha256(raw).hexdigest())
        if raw.startswith(b'\x1f\x8b'):
            raw = gzip.decompress(raw)
        if raw.startswith(b'%PDF'):
            pdf = CACHE / f'{number:03}.pdf'
            pdf.write_bytes(raw)
            from pypdf import PdfReader
            plain = '\n'.join(page.extract_text() or '' for page in PdfReader(pdf).pages)
        else:
            decoded = raw.decode('utf-8', errors='replace')
            parser = Text()
            parser.feed(decoded)
            plain = '\n'.join(parser.parts)
            title = re.search(r'<title[^>]*>(.*?)</title>', decoded, re.S | re.I)
            meta['title'] = re.sub('<[^>]+>', '', title[1]).strip() if title else url
        path.write_text(plain)
        meta.update(status='retrieved' if len(plain) >= 900 else 'insufficient-content',
                    text_characters=len(plain), cache=str(path.relative_to(ROOT)))
    except Exception as error:
        meta.update(status='retrieval-gap', error=str(error))
    meta_path.write_text(json.dumps(meta, indent=2) + '\n')
    return meta


def main():
    CACHE.mkdir(exist_ok=True)
    DATA.mkdir(parents=True, exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=10) as pool:
        results = sorted(pool.map(fetch, RECORDS), key=lambda x: x['number'])
    (DATA / 'sources.json').write_text(json.dumps(results, indent=2) + '\n')
    for result in results:
        print(f"{result['number']:03} {result['status']} {result.get('text_characters', 0)} {result.get('error', '')}")


if __name__ == '__main__':
    main()
