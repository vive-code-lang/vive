/* Run the original registered probe with only FFmpeg's required input padding. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "libavformat/avformat.h"
#include "libavformat/demux.h"
#include "libavutil/log.h"

int main(int argc,char **argv)
{
    av_log_set_level(AV_LOG_QUIET);
    size_t page=sysconf(_SC_PAGESIZE);
    uint8_t *pages=mmap(NULL,page*2,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
    if(pages==MAP_FAILED || mprotect(pages+page,page,PROT_NONE)) return 1;
    if(argc<2) return 1;
    const FFInputFormat **formats=calloc(argc-1,sizeof(*formats));
    if(!formats) return 1;
    for(int i=1;i<argc;i++){
        const AVInputFormat *f=av_find_input_format(argv[i]);
        if(!f || !(formats[i-1]=ffifmt(f))->read_probe) return 2;
    }
    uint32_t hdr[2];
    while(fread(hdr,sizeof(hdr),1,stdin)==1){
        uint32_t tag=hdr[0],n=hdr[1];
        if(tag>=(unsigned)argc-1 || n>page-AVPROBE_PADDING_SIZE) return 3;
        uint8_t *data=pages+page-n-AVPROBE_PADDING_SIZE;
        if(fread(data,1,n,stdin)!=n) return 4;
        memset(data+n,0,AVPROBE_PADDING_SIZE);
        AVProbeData p={.filename="registered.image",.buf=data,.buf_size=n};
        int score=formats[tag]->read_probe(&p);
        if(fwrite(&score,sizeof(score),1,stdout)!=1) return 5;
    }
    free(formats);
    return ferror(stdin) || munmap(pages,2*page);
}
