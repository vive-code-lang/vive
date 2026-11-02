"""Replay the 480 accepted original FFmpeg port Netpbm groups in their original participant orders."""
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[3]))
from reservation_products.images.netpbm_endian.schedule import main

if __name__=='__main__':
    main('netpbm-endian-donor')
