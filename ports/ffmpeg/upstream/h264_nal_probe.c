/* Build once against the stock tree and once against the configured Vive tree.
 * Including the pinned source exposes both static helpers to the same probe. */
#include "libavcodec/h2645_parse.c"

static int prefix_diagnostics;
static void prefix_log(void *ctx, int level, const char *fmt, va_list args)
{
    prefix_diagnostics += level == AV_LOG_ERROR;
}

int probe_length(const uint8_t *data, int size, int width, int *cursor, int *diagnostics)
{
    prefix_diagnostics = 0;
    av_log_set_callback(prefix_log);
    int result = get_nalsize(width, data, size, cursor, NULL);
    av_log_set_callback(av_log_default_callback);
    *diagnostics = prefix_diagnostics;
    return result;
}

static void setup(H2645RBSP *rbsp, H2645NAL *nal, int n, int track)
{
    rbsp->rbsp_buffer_alloc_size = n + AV_INPUT_BUFFER_PADDING_SIZE + 11;
    rbsp->rbsp_buffer = av_malloc(rbsp->rbsp_buffer_alloc_size);
    memset(rbsp->rbsp_buffer, 0xa5, rbsp->rbsp_buffer_alloc_size);
    if (track) {
        nal->skipped_bytes_pos_size = 1;
        nal->skipped_bytes_pos = av_malloc(sizeof(*nal->skipped_bytes_pos));
    }
}

int probe(const uint8_t *input, int length, int small, int track, int minimum,
          int trim, int *fields, uint8_t *payload, int *positions)
{
    uint8_t *src = av_mallocz(length + AV_INPUT_BUFFER_PADDING_SIZE);
    memcpy(src, input, length);
    H2645RBSP rbsp = {0};
    H2645NAL nal = {0};
    setup(&rbsp, &nal, length, track);
    rbsp.rbsp_buffer_size = 11;
    int consumed = ff_h2645_extract_rbsp(src, length, &rbsp, &nal, small);
    if (consumed < 0)
        goto done;
    fields[0] = consumed;
    fields[1] = nal.raw_size;
    fields[2] = nal.size;
    fields[3] = nal.skipped_bytes;
    fields[4] = nal.data == src;
    fields[5] = rbsp.rbsp_buffer_size;
    fields[6] = nal.skipped_bytes_pos_size;
    fields[7] = get_bit_length(&nal, minimum, trim);
    fields[8] = find_next_start_code(src, src + length);
    if (nal.raw_data != src || (nal.data != src && nal.data != rbsp.rbsp_buffer + 11))
        abort();
    memcpy(payload, nal.data, nal.size);
    if (nal.skipped_bytes)
        memcpy(positions, nal.skipped_bytes_pos, nal.skipped_bytes * sizeof(int));
    if (nal.data != src)
        for (int i = 0; i < AV_INPUT_BUFFER_PADDING_SIZE; ++i)
            if (nal.data[nal.size+i] != 0)
                abort();
done:
    av_free(nal.skipped_bytes_pos);
    av_free(rbsp.rbsp_buffer);
    av_free(src);
    return consumed;
}

int probe_denied_positions(void)
{
    uint8_t src[25 + AV_INPUT_BUFFER_PADDING_SIZE] = { 0 }, decoded[20];
    for (int i = 0; i < 5; ++i) {
        src[5*i] = decoded[4*i] = 0x51 + i;
        decoded[4*i+1] = decoded[4*i+2] = 0;
        src[5*i+3] = 3;
        src[5*i+4] = decoded[4*i+3] = 0x81 + i;
    }
    for (int cap = 1; cap <= 4; cap *= 2) {
        H2645RBSP rbsp = {0};
        H2645NAL nal = {.skipped_bytes = 42};
        setup(&rbsp, &nal, 25, 1);
        av_max_alloc(cap * sizeof(int));
        int ret = ff_h2645_extract_rbsp(src, 25, &rbsp, &nal, 1);
        av_max_alloc(SIZE_MAX);
        int prefix = 4 * cap + 3;
        int refused = ret == AVERROR(ENOMEM) && !nal.skipped_bytes_pos &&
                      !nal.skipped_bytes_pos_size && !rbsp.rbsp_buffer_size &&
                      nal.skipped_bytes == cap + 1 &&
                      !memcmp(rbsp.rbsp_buffer, decoded, prefix) && rbsp.rbsp_buffer[prefix] == 0xa5;
        av_free(nal.skipped_bytes_pos);
        av_free(rbsp.rbsp_buffer);
        if (!refused)
            return 0;
    }
    return 1;
}

/* Keep FFmpeg's workspace across packets, as its decoder does. The input
 * includes the zero padding required by the stock C scanner. */
uint64_t measure(const uint8_t *src, int length, int small, int reps)
{
    H2645RBSP rbsp = {0};
    H2645NAL nal = {0};
    setup(&rbsp, &nal, length, 1);
    uint64_t sum = 0;
    for (int i = 0; i < reps; ++i) {
        rbsp.rbsp_buffer_size = 0;
        int c = ff_h2645_extract_rbsp(src, length, &rbsp, &nal, small);
        if (c < 0)
            abort();
        sum += c + nal.size + nal.skipped_bytes +
               get_bit_length(&nal, 1, 1) + (nal.data == src);
    }
    av_free(nal.skipped_bytes_pos);
    av_free(rbsp.rbsp_buffer);
    return sum;
}

#ifdef H264_NAL_SANITIZE
int main(void)
{
    uint32_t state = 2645;
    uint8_t raw[257], out[257];
    int positions[257], fields[9];
    for (int k = 0; k < 20000; ++k) {
        int size = k % 257;
        for (int j = 0; j < size; ++j) {
            state = 1664525U * state + 1013904223U;
            unsigned v = state >> 25;
            raw[j] = v % 3 ? v % 6 : 0;
        }
        if (probe(raw, size, k & 1, (k >> 1) & 1, 1 + (k % 3 == 0),
                  (k >> 2) & 1, fields, out, positions) < 0)
            return 1;
    }
    return !probe_denied_positions();
}
#endif

