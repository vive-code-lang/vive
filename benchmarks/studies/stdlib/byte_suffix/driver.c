#include <assert.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <valgrind/callgrind.h>

typedef bool scan(const uint8_t *, size_t, uint64_t, uint64_t *);
scan vive_byte_trim_end, cpp_reverse_find, cpp_words, rust_reverse_find, rust_words;
int main(int argc, char **argv) {
    assert(argc==3);
    scan *methods[]={vive_byte_trim_end, cpp_reverse_find, cpp_words, rust_reverse_find, rust_words};
    int selected=atoi(argv[1]);
    assert(selected>=0 && selected<5);
    FILE *input=fopen(argv[2],"rb");
    assert(input && !fseek(input,0,SEEK_END));
    size_t size=(size_t)ftell(input);
    rewind(input);
    uint8_t *data=malloc(size);
    assert(data && fread(data,1,size,input)==size);
    fclose(input);
    uint64_t expected=size;
    while (expected && !data[expected-1]) --expected;
    uint64_t result=UINT64_MAX;
    for (int i=0; i<4; i++)
        assert(methods[selected](data,size,0,&result) && result==expected);
    CALLGRIND_TOGGLE_COLLECT;
    for (int i=0; i<64; i++)
        assert(methods[selected](data,size,0,&result) && result==expected);
    CALLGRIND_TOGGLE_COLLECT;
    printf("%zu bytes, %lu kept, 64 calls\n",size,(unsigned long)result);
    free(data);
}
