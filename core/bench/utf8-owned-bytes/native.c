#include "../owned-vector/owner_trace.h"
#include "unit.c"

#ifdef OBSERVE_TEXT
static struct block prior[trace_capacity];
static unsigned saved_count, saved_attempts, checks;

bool text_checkpoint(uint64_t phase) {
    assert(phase == ++checks);
    if (phase == 1) {
        saved_count = count;
        saved_attempts = attempts;
        memcpy(prior, live, count * sizeof(*live));
    } else {
        assert(count == saved_count && attempts == saved_attempts && n_events == 0);
        for (unsigned i=0; i<count; ++i) {
            assert(live[i].ptr == prior[i].ptr && live[i].bytes == prior[i].bytes);
            assert(live[i].attempt == prior[i].attempt);
        }
    }
    return true;
}
#endif

int main(void) {
    uint64_t prep, mode, cut, denied;
    char hex[2049];
    while (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %2048s",
                 &prep, &mode, &cut, &denied, hex) == 5) {
        uint8_t src[1024], frame[1090];
        size_t size = hex[0]=='-' ? 0 : strlen(hex)/2;
        for (size_t i=0; i<size; ++i) {
            unsigned b;
            assert(sscanf(hex+2*i,"%2x",&b)==1);
            src[i]=(uint8_t)b;
        }
        memset(frame,0xa5,sizeof(frame));
        uint64_t result = UINT64_MAX;
        trace_begin(denied==UINT64_MAX ? -1 : (int)denied);
#ifdef OBSERVE_TEXT
        checks=0;
#endif
        bool ok=vive_text_history(src,size,frame+1,size+64,prep,mode,cut,&result);
        assert(count==0 && n_events==0 && frame[0]==0xa5);
#ifdef OBSERVE_TEXT
        assert(checks==(ok ? 3 : 0));
#endif
        size_t used=0;
        if (ok) {
            uint64_t tag, len; memcpy(&tag,frame+1,8); memcpy(&len,frame+41,8);
            assert(tag==result && len <= size);
            used=64+(size_t)len;
        } else assert(result==UINT64_MAX);
        for (size_t i=used+1; i<=size+65; ++i) assert(frame[i]==0xa5);
        printf("%u %u",ok,attempts);
        if (ok) {
            putchar(' ');
            for (size_t i=0; i<used; ++i) printf("%02x",frame[i+1]);
        }
        putchar('\n');
    }
}
