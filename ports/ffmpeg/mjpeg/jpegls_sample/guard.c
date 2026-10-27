/* A decoder translation-unit fixture. Entropy has FFmpeg's required padding.
   Only the picture and the previous row are put against unreadable pages. */
#undef NDEBUG
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <unistd.h>

static uint8_t *test_pages(size_t bytes, int layout, uint8_t **mapping, size_t *length)
{
    size_t page = sysconf(_SC_PAGESIZE);
    size_t area = (bytes + page - 1) / page * page;
    *length = area + 2 * page;
    *mapping = mmap(NULL, *length, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(*mapping != MAP_FAILED);
    assert(!mprotect(*mapping, page, PROT_NONE));
    assert(!mprotect(*mapping + page + area, page, PROT_NONE));
    if (layout == 0)
        return *mapping + page;
    return *mapping + page + area - bytes;
}

int main(int argc, char **argv)
{
    assert(argc == 5);
    const int width = atoi(argv[1]), height = 2, layout = atoi(argv[2]);
    const int bit_count = atoi(argv[3]), bpp = atoi(argv[4]);
    const size_t row_bytes = 3 * width, frame_bytes = row_bytes * height;
    uint8_t *zero_map, *frame_map;
    size_t zero_len, frame_len;
    uint8_t *zero = test_pages(row_bytes, layout, &zero_map, &zero_len);
    uint8_t *frame = test_pages(frame_bytes, layout, &frame_map, &frame_len);
    if (row_bytes)
        memset(zero, 0, row_bytes);
    if (frame_bytes)
        memset(frame, 0xa5, frame_bytes);
    uint8_t entropy[64+AV_INPUT_BUFFER_PADDING_SIZE] = {0};
    memset(entropy, 0xff, (bit_count+7)/8);

    MJpegDecodeContext *s = av_mallocz(sizeof(*s));
    assert(s);
    s->avctx = avcodec_alloc_context3(NULL);
    s->jls_state = av_mallocz(sizeof(*s->jls_state));
    s->picture_ptr = av_frame_alloc();
    assert(s->avctx && s->jls_state && s->picture_ptr);
    s->picture_ptr->data[0] = frame;
    s->picture_ptr->linesize[0] = row_bytes;
    s->nb_components = 3;
    s->width = width;
    s->height = height;
    s->bits = bpp;
    s->jls_state->bpp = bpp;
    ff_jpegls_reset_coding_parameters(s->jls_state, 0);
    ff_jpegls_init_state(s->jls_state);
    assert(init_get_bits(&s->gb, entropy, bit_count) == 0);
    int decoded = 0;
    int rc = jls_decode_sample_rows(s, s->jls_state, zero, &decoded);
    printf("%d %d %d\n", rc, decoded, get_bits_count(&s->gb));
    if (frame_bytes)
        assert(fwrite(frame, 1, frame_bytes, stdout) == frame_bytes);
    av_frame_free(&s->picture_ptr);
    av_free(s->jls_state);
    avcodec_free_context(&s->avctx);
    av_free(s);
    assert(!munmap(zero_map, zero_len));
    assert(!munmap(frame_map, frame_len));
}
