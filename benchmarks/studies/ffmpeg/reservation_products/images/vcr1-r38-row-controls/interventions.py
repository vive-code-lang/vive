"""Reproduce the R38 altered packed-carry programs and their held-packet controls."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]))
from reservation_products import studies
from reservation_products.images.vcr1_rows.intervention import arguments,marker_products,media


def main():
    args = arguments(__doc__)
    if args.original:
        actors = {k:Path(v) for k,v in (item.split('=',1) for item in args.original)}
    else:
        study = studies()['vcr1-r38-row-controls']
        arms = [origin+'-core-'+policy+'-packed' for origin in ('release','git') for policy in ('parent','selected')]
        products = marker_products(study,args,'packed',arms,HERE/'marker.patch')
        actors = {arm:products/arm for arm in arms}
    (args.artifacts/'receipt.json').write_text(json.dumps(media(args,actors),indent=2)+'\n')


if __name__=='__main__':
    main()
