/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "spectrum.h"
#include <inttypes.h>
#include <string.h>

int main(int argc, char **argv)
{
    if (argc!=2) return 2;
    bool pipe=!strcmp(argv[1],"-");
    FILE *in=pipe?stdin:fopen(argv[1],"rb");
    if (!in) return 2;
    struct Mp3SpectrumReader reader={.raw={.input=in,.allow_short_audio=true},.seekable=!pipe};
    if (!pipe) {
        if (fseek(in,0,SEEK_END)) return 2;
        long size=ftell(in);
        if (size<0 || fseek(in,0,SEEK_SET)) return 2;
        reader.file_size=(uint64_t)size;
    }
    int rc=0;
    for (;;) {
        struct Mp3Spectrum f,old;
        memset(&f,0xb5,sizeof f);
        memcpy(&old,&f,sizeof f);
        if (!mp3_spectrum_next(&reader,&f)) {
            if (memcmp(&old,&f,sizeof f)) return 3;
            fprintf(stderr,"refused at physical end %"PRIu64"\n",reader.raw.offset);
            rc=1;break;
        }
        if (!f.coefficients) break;
        fprintf(stderr,"%"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64"\n",
                f.offset,f.rows,f.concealed,f.channels,f.rate,f.pts,f.first_sample,f.samples);
        if (fwrite(f.coefficients,1152,f.rows,stdout)!=f.rows || fflush(stdout)) return 2;
    }
    if (!pipe) fclose(in);
    return rc;
}
