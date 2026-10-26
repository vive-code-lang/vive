/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
// Independent offline check for the no-allocation assumption in warm inflate.
// This invokes the same replay path without reading the clock.
#define main diagnostic_main
#include "png_profile.c"
#undef main
static voidpf deny_alloc(voidpf opaque, uInt items, uInt size) {
    (void)opaque;
    fprintf(stderr,"warm inflate allocated %u x %u\n",items,size);
    exit(2);
}
int main(int argc, char **argv) {
    insist(argc==3,"idat rgba");
    Profile p={0}; dispatch(&p); preflight(&p,argv[1],argv[2]);
    p.inflater.zstream.zalloc=deny_alloc;
    for (int i=0;i<12;i++) {
        insist(inflateReset(&p.inflater.zstream)==Z_OK,"inflate reset");
        inflate_rows(&p,0);
    }
    puts("warm_inflate_replays=12 zalloc_calls=0");
    ff_inflate_end(&p.inflater);
    av_free(p.idat); av_free(p.oracle); av_free(p.encoded);
    av_free(p.dest); av_free(p.zero); av_free(p.crow-15);
    return 0;
}
