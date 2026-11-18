/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavcodec/defs.h"
#include "libavformat/avformat.h"
#include "libavutil/mem.h"
#include "config.h"
#if CONFIG_LIBVIVE_MKV_BLOCKS
#include "mkv_frame.h"
#endif

static int frame(AVBufferRef *block, uint8_t *data, size_t size, int emit, AVBufferRef **result)
{
#if CONFIG_LIBVIVE_MKV_BLOCKS
    uint64_t out;
    if (!vive_mkv_frame_buffer((uintptr_t)block, (uintptr_t)data, size, AV_INPUT_BUFFER_PADDING_SIZE, emit, &out))
        return 0;
    *result = (void *)(uintptr_t)out;
#else
    *result = NULL;
    if (emit)
        *result = block ? av_buffer_ref(block) :
                  av_buffer_create(data, size + AV_INPUT_BUFFER_PADDING_SIZE, NULL, NULL, 0);
    if (!block && !*result)
        av_free(data);
    if (emit && !*result) return 0;
#endif
    return 1;
}

int main(void)
{
    const size_t len = 32, span = len + AV_INPUT_BUFFER_PADDING_SIZE;
    AVBufferRef *block = av_buffer_alloc(span), *result;
    if (!block || !av_find_input_format("matroska")) return 1;
    if (!frame(block, block->data, len, 1, &result) || result->buffer != block->buffer ||
        av_buffer_get_ref_count(block) != 2) return 1;
    av_buffer_unref(&result);
    if (!frame(block, block->data, len, 0, &result) || result || av_buffer_get_ref_count(block) != 1) return 1;
    av_max_alloc(1);
    int status = frame(block, block->data, len, 1, &result);
    av_max_alloc(SIZE_MAX);
    if (status || av_buffer_get_ref_count(block) != 1) return 1;
    av_buffer_unref(&block);
    uint8_t *data = av_mallocz(span);
    if (!data || !frame(NULL, data, len, 1, &result) || result->data != data || result->size != span) return 1;
    av_buffer_unref(&result);
    data = av_mallocz(span);
    if (!data || !frame(NULL, data, len, 0, &result) || result) return 1;
    data = av_mallocz(span);
    if (!data) return 1;
    av_max_alloc(1);
    status = frame(NULL, data, len, 1, &result);
    av_max_alloc(SIZE_MAX);
    if (status) return 1;
    puts("shared twice, borrowed skip and failure preserved block, padded adoption, owned skip and failure released");
    return 0;
}
