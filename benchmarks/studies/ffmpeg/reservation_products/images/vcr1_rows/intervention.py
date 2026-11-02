"""Build an altered ATI carry with the same SDK and check every luma, chroma and retained packet byte."""
import argparse
from pathlib import Path
import shutil
import subprocess
from types import SimpleNamespace

from benchmarks.source_patches import apply_patch, source_cache
from reservation_products.images.linked_client import link
from reservation_products.images.registered_avi.receiver import whole_decode
from reservation_products.images.vcr1_rows.build import build
from reservation_products.prepare import source_exporter

HERE = Path(__file__).resolve().parent


def arguments(description):
    parser = argparse.ArgumentParser(description=description)
    for name in ('sources','cache','artifacts','archive','film','packets','golden'):
        parser.add_argument('--'+name,type=Path,required=True)
    parser.add_argument('--release',type=Path,help='the independent FFmpeg 8.1.1 release tarball')
    parser.add_argument('--cc',default='clang-18')
    parser.add_argument('--jobs',type=int,default=4)
    parser.add_argument('--original',action='append',default=[],help='grade an original role=program-directory')
    args = parser.parse_args()
    for name in ('sources','cache','artifacts','archive','film','packets','golden'):
        setattr(args,name,getattr(args,name).resolve())
    args.artifacts.mkdir(parents=True,exist_ok=True)
    return args


def marker_products(study,args,body,arms,patch):
    legacy = study.source(args.artifacts/'marker-sources', body)
    artifacts = source_cache(args.artifacts, 'vcr1-marker', [(legacy, patch)])
    sources = artifacts/'marker-sources'
    root = sources/'reservation-products'
    root.mkdir(parents=True,exist_ok=True)
    issuers = root/'issuers'
    if not issuers.exists():
        issuers.symlink_to(args.sources/'reservation-products/issuers',target_is_directory=True)
    for role,spec in study.manifest['sources'].items():
        if 'issuer' in spec:
            continue
        target = study.source(sources,role)
        target.parent.mkdir(parents=True,exist_ok=True)
        if target.exists():
            continue
        original = study.source(args.sources,role)
        if role==body:
            shutil.copytree(original,target)
            apply_patch(target, patch, '--whitespace=nowarn')
        else:
            target.symlink_to(original,target_is_directory=True)
    cache = artifacts/'marker-products'
    sdk = cache/'historical/registered-avi-products/vcr1'
    sdk.parent.mkdir(parents=True,exist_ok=True)
    if not sdk.exists():
        sdk.symlink_to(args.cache/'historical/registered-avi-products/vcr1',target_is_directory=True)
    options = SimpleNamespace(cache=cache,sources=sources,archive=args.archive,cc=args.cc,jobs=args.jobs,
                              arm=arms,tools={'release':args.release} if args.release else {})
    options.native_c = source_exporter(study,options,study.manifest['compiler'])
    build(study,options)
    products = study.output(cache)
    project = study.source(sources,study.manifest['held_source'])
    for arm in arms:
        origin = arm.split('-',1)[0]
        actor = products/arm
        callback = products/'callbacks'/origin/'components/libavcodec/vcr1.o'
        link(project,sdk/origin/'build',HERE/'held.c',actor/'held',args.artifacts/'held-build.log',
             [callback],[actor/'libvive_vcr1.a'],('-O2',))
    return products


def altered_pixels(original):
    expected = bytearray(original)
    for frame in range(0,len(original),176*144+2*44*36):
        for y in range(144):
            row = frame+y*176
            for x in range(176):
                expected[row+x] = (expected[row+x]+x//4)%256
    changed = sum(a!=b for a,b in zip(original,expected))
    if changed!=3170304:
        raise ValueError('the independent 128-frame carry marker changed a different output footprint')
    return bytes(expected),changed


def media(args,actors):
    expected,difference = altered_pixels(args.golden.read_bytes())
    film = args.film.read_bytes()
    prefix = args.packets.read_bytes()[:16016]
    results = {}
    for arm,actor in actors.items():
        count = {}
        for mode,input_path,feed in (('file',args.film,None),('pipe','pipe:0',film)):
            packet = args.artifacts/(arm+'-'+mode+'.packet')
            for job,command in ((mode,whole_decode(actor/'ffmpeg',input_path,'yuv410p')),
                                ('held-'+mode,[actor/'held',input_path,packet])):
                child = subprocess.run(command,input=feed,capture_output=True,check=True)
                if child.stdout!=expected:
                    raise ValueError(arm+' '+job+' changed the independently predicted frame bytes')
                count[job] = len(child.stdout)
            if packet.read_bytes()!=prefix:
                raise ValueError(arm+' '+mode+' changed the retained first packet')
        child = subprocess.run([actor/'resident','1',args.packets],capture_output=True,check=True)
        if child.stdout!=expected:
            raise ValueError(arm+' resident changed the independently predicted frame bytes')
        count['resident'] = len(child.stdout)
        results[arm] = {'complete_frames':128,'changed_luma_samples':difference,'verified_pixel_bytes':len(expected),
                        'held_packet_bytes':len(prefix),'route_bytes':count}
    return results
