/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included after mp3dec.c so the stock and checked static tag readers run on
 * the same AVIO callbacks. The normal demuxer registration stays intact. */
/* Keep the observer's positioning and inspection out of the parser trace. */
#undef avio_tell
#undef avio_seek

#include "libavutil/file.h"
#include "libavutil/mem.h"
#include "libavutil/replaygain.h"

typedef struct Input {
    const uint8_t *data;
    int64_t size, pos;
    int chunk;
} Input;

static int read_chunk(void *opaque, uint8_t *dst, int size)
{
    Input *in = opaque;
    int used = FFMIN3(size, in->chunk, in->size - in->pos);
    printf("read %"PRId64" %d %d\n", in->pos, size, used);
    if (!used)
        return AVERROR_EOF;
    memcpy(dst, in->data + in->pos, used);
    in->pos += used;
    return used;
}

static int64_t seek_input(void *opaque, int64_t pos, int whence)
{
    Input *in = opaque;
    printf("seek %"PRId64" %d\n", pos, whence);
    if (whence == AVSEEK_SIZE)
        return in->size;
    if (whence == SEEK_END)
        pos += in->size;
    else if (whence == SEEK_CUR)
        pos += in->pos;
    else if (whence != SEEK_SET)
        return AVERROR(EINVAL);
    if (pos < 0 || pos > in->size)
        return AVERROR(EINVAL);
    return in->pos = pos;
}

static void log_tag(void *ctx, int level, const char *fmt, va_list args)
{
    printf("log %d ", level);
    vprintf(fmt, args);
}

int main(int argc, char **argv)
{
    uint8_t *data, *buffer;
    size_t size;
    AVFormatContext *s = avformat_alloc_context();
    AVStream *st = avformat_new_stream(s, NULL);
    MP3DecContext *mp3 = av_mallocz(sizeof(*mp3));
    FFStream *sti = ffstream(st);
    const AVDictionaryEntry *entry;
    Input input;
    int rc;
    if (argc != 8 || av_file_map(argv[1], &data, &size, 0, NULL) < 0)
        return 2;
    input = (Input){data, size, 0, atoi(argv[4])};
    buffer = av_malloc(atoi(argv[3]));
    s->pb = avio_alloc_context(buffer, atoi(argv[3]), 0, &input, read_chunk, NULL,
                               atoi(argv[2]) ? seek_input : NULL);
    s->iformat = &ff_mp3_demuxer.p;
    s->priv_data = mp3;
    mp3->class = (AVClass *)ff_mp3_demuxer.p.priv_class;
    mp3->usetoc = atoi(argv[5]) & 1;
    if (atoi(argv[5]) & 2)
        s->flags |= AVFMT_FLAG_FAST_SEEK;
    st->time_base = (AVRational){1, 14112000};
    st->start_time = atoi(argv[7]);
    if (avio_seek(s->pb, atoi(argv[6]), SEEK_SET) < 0)
        return 3;
    av_log_set_callback(log_tag);
    rc = mp3_parse_vbr_tags(s, st, atoi(argv[6]));
    printf("status %d\n", rc);
    printf("cursor %"PRId64" %"PRId64" %d %d %td %td %lu %d\n", avio_tell(s->pb),
           input.pos, s->pb->eof_reached, s->pb->error, s->pb->buf_ptr - s->pb->buffer,
           s->pb->buf_end - s->pb->buffer, s->pb->checksum, !!s->pb->update_checksum);
    printf("tag %u %u %u %d %d %d %d\n", mp3->frames, mp3->header_filesize,
           mp3->frame_duration, mp3->is_cbr, mp3->xing_toc, mp3->start_pad, mp3->end_pad);
    printf("stream %"PRId64" %"PRId64" %"PRId64" %"PRId64" %"PRId64" %"PRId64"\n",
           st->start_time, st->duration, st->codecpar->bit_rate, sti->start_skip_samples,
           sti->first_discard_sample, sti->last_discard_sample);
    if ((entry = av_dict_get(st->metadata, "encoder", NULL, 0)))
        printf("encoder %s\n", entry->value);
    for (int i = 0; i < st->codecpar->nb_coded_side_data; i++) {
        AVPacketSideData *sd = &st->codecpar->coded_side_data[i];
        if (sd->type == AV_PKT_DATA_REPLAYGAIN) {
            AVReplayGain *g = (AVReplayGain *)sd->data;
            printf("gain %d %u %d %u\n", g->track_gain, g->track_peak, g->album_gain, g->album_peak);
        }
    }
    for (int i = 0; i < avformat_index_get_entries_count(st); i++) {
        const AVIndexEntry *e = avformat_index_get_entry(st, i);
        printf("index %"PRId64" %"PRId64" %d\n", e->pos, e->timestamp, e->flags);
    }
    av_freep(&s->pb->buffer);
    avio_context_free(&s->pb);
    avformat_free_context(s);
    av_file_unmap(data, size);
    return 0;
}
