#include "../utf8-owned-bytes/native.c"

bool split_checkpoint(uint64_t phase,uint64_t suffix_bytes) {
    static struct block original;
    static unsigned originals;
    static bool armed;
    if (phase==1) {
        assert(!armed && count<=1);
        originals=count;
        if (count) original=live[0];
        armed=true;
    } else {
        assert(phase==2 && armed && count==originals+(suffix_bytes!=0));
        if (originals) {
            struct block left=live[index_of(original.ptr)];
            assert(left.bytes==original.bytes && left.attempt==original.attempt);
        }
        if (suffix_bytes) {
            struct block right=live[count-1];
            assert(right.ptr!=original.ptr && right.bytes==8*((suffix_bytes+7)/8));
        }
        armed=false;
    }
    return true;
}
