/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include "fixed.h"
#include <inttypes.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

int main(int argc,char **argv)
{
    bool render=argc==3 && !strcmp(argv[1],"--raw");
    if(argc!=2 && !render)return 2;
    const char *path=argv[argc-1];
    bool pipe=!strcmp(path,"-");
    FILE *in=pipe?stdin:fopen(path,"rb");
    if(!in)return 2;
    struct stat st={0};
    if(!pipe && fstat(fileno(in),&st))return 2;
    struct Mp3FixedReader reader;
    mp3_fixed_init(&reader,in,!pipe,(uint64_t)st.st_size);
    int status=0;
    if(render){
        struct Mp3Pcm first;
        if(!mp3_fixed_next(&reader,&first) || !first.data || !mp3_fixed_write(&reader,&first,stdout))status=1;
        if(!pipe)fclose(in);
        return status;
    }
    for(;;){
        struct Mp3Pcm frame,old;
        memset(&frame,0xb5,sizeof frame);memcpy(&old,&frame,sizeof old);
        if(!mp3_fixed_next(&reader,&frame)){
            if(memcmp(&frame,&old,sizeof frame))return 3;
            fprintf(stderr,"refused at physical end %"PRIu64"\n",reader.spectra.raw.offset);
            status=1;break;
        }
        if(!frame.data)break;
        if(fwrite(frame.data,1,(size_t)frame.bytes,stdout)!=frame.bytes || fflush(stdout))return 2;
        fprintf(stderr,"%"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64" %"PRIu64"\n",
                frame.packet_offset,frame.pts,frame.samples,frame.channels,frame.rate);
    }
    if(!pipe)fclose(in);
    return status;
}
