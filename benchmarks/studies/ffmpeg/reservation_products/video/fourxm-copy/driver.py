# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Link the original predictor histogram wrapper into the registered 4XM resident client."""
import json

from reservation_products.video.build import base, build as build_products, call, link, recipe
from reservation_products.video.fourxm.driver import jobs


def build(study, args):
    build_products(study, args)
    if args.arm and 'prior' not in args.arm:
        return
    spec = study.manifest
    _, sdk = base(args, spec['expanded_upstream'], spec['extra_upstream_flags'], spec['upstream_profile'])
    prior = study.output(args.cache)/'prior'
    wrapper = prior/'histogram.o'
    call([args.cc, '-O3', '-c', study.directory/'histogram.c', '-o', wrapper])
    command = recipe(sdk, 'ffmpeg_g', 'libavcodec/libavcodec.a')
    command.insert(1, '-Wl,--wrap=vive_fourxm_predict')
    libraries = json.loads((prior/'providers/libraries.json').read_text())
    link(sdk, command, [prior/'4xm.o', wrapper], libraries, prior/'histogram', prior/'resident.o')
