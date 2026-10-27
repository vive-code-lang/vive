"""Link the auxiliary first-result oracle to the unmodified release MemoryNodeStore."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from defra_release import rust_command

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('rustc','target','out'):p.add_argument('--'+name,type=Path,required=True)
    p.add_argument('--db-build',required=True)
    args=p.parse_args()
    cmd=rust_command(args.rustc,args.target,args.db_build,('futures',))
    subprocess.run([*cmd,HERE/'aux_oracle.rs','-o',args.out],check=True)
