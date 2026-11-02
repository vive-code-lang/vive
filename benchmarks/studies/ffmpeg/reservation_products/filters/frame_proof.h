/* Serialize the complete visible frame and metadata outside the measured graph. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "libavutil/dict.h"
#include "libavutil/frame.h"
#include "libavutil/imgutils.h"
#include "libavutil/mem.h"
#include "libavutil/samplefmt.h"

static void write_frame(const AVFrame *frame)
{
    int64_t shape[] = {frame->pts, frame->format, frame->width, frame->height,
                       frame->nb_samples, frame->ch_layout.nb_channels, av_dict_count(frame->metadata)};
    fwrite(shape, sizeof(shape), 1, stdout);
    const AVDictionaryEntry *entry = NULL;
    while ((entry = av_dict_iterate(frame->metadata, entry))) {
        fwrite(entry->key, 1, strlen(entry->key) + 1, stdout);
        fwrite(entry->value, 1, strlen(entry->value) + 1, stdout);
    }
    if (frame->nb_samples) {
        int planar = av_sample_fmt_is_planar(frame->format);
        int channels = frame->ch_layout.nb_channels;
        size_t bytes = (size_t)frame->nb_samples * av_get_bytes_per_sample(frame->format) * (planar ? 1 : channels);
        for (int plane = 0; plane < (planar ? channels : 1); ++plane)
            fwrite(frame->extended_data[plane], 1, bytes, stdout);
    } else {
        int size = av_image_get_buffer_size(frame->format, frame->width, frame->height, 1);
        uint8_t *image = av_malloc(size);
        av_image_copy_to_buffer(image, size, (const uint8_t * const *)frame->data, frame->linesize,
                                frame->format, frame->width, frame->height, 1);
        fwrite(image, 1, size, stdout);
        av_free(image);
    }
}
