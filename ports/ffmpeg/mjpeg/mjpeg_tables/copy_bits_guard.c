/* Check the original ff_copy_bits against independent MSB-first bit placement. */
#include <assert.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>
#include "libavcodec/put_bits.h"

static void write_bit(uint8_t *dst, unsigned pos, unsigned bit)
{
    dst[pos / 8] |= bit << (7 - pos % 8);
}

static void one_case(unsigned length, unsigned prefix, int padded)
{
    unsigned n = (length+7)/8, page = sysconf(_SC_PAGESIZE);
    uint8_t *map = mmap(NULL, 2*page, PROT_READ|PROT_WRITE, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
    assert(map != MAP_FAILED && !mprotect(map+page, page, PROT_NONE));
    uint8_t *src = map+page-n-(padded ? 64 : 0);
    uint8_t output[160] = {0}, expected[160] = {0};
    for (unsigned i = 0; i < n; i++)
        src[i] = (uint8_t)(i*73 + length*7 + 19);
    for (unsigned i = 0; i < prefix; i++)
        write_bit(expected, i, (0x55 >> (prefix-1-i)) & 1);
    for (unsigned i = 0; i < length; i++)
        write_bit(expected, prefix+i, (src[i/8] >> (7-i%8)) & 1);
    PutBitContext pb;
    init_put_bits(&pb, output, sizeof(output));
    if (prefix)
        put_bits(&pb, prefix, 0x55 & ((1U<<prefix)-1));
    ff_copy_bits(&pb,src,length);
    assert(put_bits_count(&pb) == prefix+length);
    flush_put_bits(&pb);
    assert(!memcmp(output,expected,sizeof(output)));
    munmap(map,2*page);
}

int main(int argc, char **argv)
{
    assert(argc==2);
    const int fixed = !strcmp(argv[1],"fixed");
    const unsigned lengths[] = {0,1,2,7,8,9,14,15,16,17,23,24,25,31,32,33,47,48,49,
                                127,128,129,247,248,249,255,256,257,263,264,265,271,272,
                                273,511,512,513,1023,1024,1025};
    int cases=0, faults=0;
    for (unsigned j=0;j<sizeof(lengths)/sizeof(*lengths);j++)
    for (unsigned prefix=0;prefix<8;prefix++) {
        unsigned n=lengths[j];
        one_case(n,prefix,1);
        pid_t child=fork();
        assert(child>=0);
        if (!child) {
            one_case(n,prefix,0);
            _exit(0);
        }
        int status;
        assert(waitpid(child,&status,0)==child);
        if (WIFSIGNALED(status)) {
            assert(!fixed && WTERMSIG(status)==SIGSEGV);
            faults++;
        } else {
            assert(WIFEXITED(status) && WEXITSTATUS(status)==0);
        }
        cases++;
    }
    assert(fixed ? faults==0 : faults>0);
    printf("%d %d\n",cases,faults);
    return 0;
}
