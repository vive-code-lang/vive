#include "../owned-vector/owner_trace.h"
#include "unit.c"

static struct block saved[2];
static unsigned saved_count, phases, donor_size;
static uint64_t refusals, retained, grew;
bool replacement_checkpoint(uint64_t phase,uint64_t tag){
    assert(phase==++phases && count<=2 && n_events==0);
    if(phase==1){saved_count=count;memcpy(saved,live,count*sizeof(*saved));return true;}
    if(donor_size){
        struct block old=saved[saved_count-1],now=live[index_of(old.ptr)];
        assert(old.ptr==now.ptr && old.attempt==now.attempt && old.bytes==now.bytes);
    }
    bool same=count==saved_count;
    for(unsigned i=0;same && i<count;++i){
        bool found=false;
        for(unsigned j=0;j<saved_count;++j)found|=live[i].ptr==saved[j].ptr && live[i].attempt==saved[j].attempt && live[i].bytes==saved[j].bytes;
        same=found;
    }
    if(tag){assert(same);++refusals;}
    if(same)++retained;else ++grew;
    return true;
}

static unsigned read_hex(const char *hex,uint8_t *raw){
    unsigned n=hex[0]=='-'?0:(unsigned)strlen(hex)/2;
    for(unsigned i=0;i<n;++i){unsigned byte;assert(sscanf(hex+2*i,"%2x",&byte)==1);raw[i]=(uint8_t)byte;}
    return n;
}
int main(void){
    uint64_t extra,lo,hi,from,limit,insert,denied;
    char left[1025],right[1025];
    while(scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %1024s %1024s",
                &extra,&lo,&hi,&from,&limit,&insert,&denied,left,right)==9){
        uint8_t a[512],b[512],out[2100];size_t n=read_hex(left,a);donor_size=read_hex(right,b);
        memset(out,0xa5,sizeof(out));trace_begin(denied==UINT64_MAX?-1:(int)denied);phases=0;
        uint64_t result=UINT64_MAX;
        bool ok=vive_replace(a,n,b,donor_size,out+1,sizeof(out)-2,extra,lo,hi,from,limit,insert,&result);
        assert(!count && !n_events && out[0]==0xa5);
#ifdef OBSERVED
        assert(phases==(ok?2:0));
#endif
        size_t used=0;
        if(ok){
            uint64_t fields[5];memcpy(fields,out+1,sizeof(fields));
            assert(fields[0]==result && fields[3]==donor_size && fields[4]<=donor_size && fields[1]<=n+donor_size);
            used=40+fields[1]+fields[3]+fields[4];assert(used<sizeof(out)-2);
        }else assert(result==UINT64_MAX);
        for(size_t i=used+1;i<sizeof(out);++i)assert(out[i]==0xa5);
        printf("%d %u",ok,attempts);if(ok){putchar(' ');for(size_t i=0;i<used;++i)printf("%02x",out[i+1]);}putchar('\n');
    }
#ifdef OBSERVED
    fprintf(stderr,"%" PRIu64 " %" PRIu64 " %" PRIu64 "\n",refusals,retained,grew);
#endif
}
