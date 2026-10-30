"""Compare a contiguous octet append with the original Rust String workload."""
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'utf8-mutate'))
from profile import offset_cases, profile, standard_cases

if __name__=='__main__':
    issuer,out=map(Path,sys.argv[1:3])
    cases=offset_cases() if '--offsets' in sys.argv[3:] else [(name,args) for name,args in standard_cases() if args[5]==0]
    profile(issuer,out,cases,HERE/'measure.vive')
