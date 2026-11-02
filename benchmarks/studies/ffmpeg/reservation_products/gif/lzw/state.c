#include <stddef.h>
#include <stdio.h>

extern void ff_lzw_decode_open(void **decoder);
extern void ff_lzw_decode_close(void **decoder);
extern const int ff_lzw_encode_state_size;
extern void *__real_av_mallocz(size_t bytes);

static size_t decoder_bytes;

void *__wrap_av_mallocz(size_t bytes) {
    decoder_bytes = bytes;
    return __real_av_mallocz(bytes);
}

int main(void) {
    void *decoder = NULL;
    ff_lzw_decode_open(&decoder);
    ff_lzw_decode_close(&decoder);
    printf("{\"decoder_mallocz_bytes\":%zu,\"encoder_state_bytes\":%d}\n",
           decoder_bytes, ff_lzw_encode_state_size);
    return 0;
}
