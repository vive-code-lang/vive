#!/usr/bin/env python3
"""Retain the original arithmetic record and repeat with the Defra toolchain."""
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import size_optimization

ROOT=Path(__file__).resolve().parents[1]


if __name__=='__main__':
    assert os.environ.get('RUSTUP_TOOLCHAIN')=='1.98.0', 'Run with RUSTUP_TOOLCHAIN=1.98.0'
    size_optimization.OUT=ROOT/'experiments/out/arithmetic-rust-1.98'
    result=size_optimization.run()
    result['recorded_at']=datetime.now(timezone.utc).isoformat()
    result['reason']='Recheck the primitive comparison using the toolchain required by the actual Defra pin; preserve round-one and Rust 1.87 records'
    path=ROOT/'docs/vive/results/arithmetic-rust-1.98.json'
    path.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps([{k:row[k] for k in ['name','bytes']} for row in result['artifacts']],indent=2))
