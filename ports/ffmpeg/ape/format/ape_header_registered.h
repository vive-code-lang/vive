/* SPDX-License-Identifier: LGPL-2.1-or-later */
static void ape_dumpinfo(AVFormatContext *, APEContext *);

static AVFormatContext *ape_input(uint64_t job)
{
    return ape_format_job(job)->format;
}
static APEContext *ape_private(uint64_t job)
{
    return ape_input(job)->priv_data;
}

bool ff_vive_apef_tell(uint64_t job, uint64_t *pos)
{
    *pos = avio_tell(ape_input(job)->pb);
    return true;
}
bool ff_vive_apef_start(uint64_t job, uint64_t junk, uint64_t version)
{
    APEContext *s = ape_private(job);
    s->junklength = junk;
    s->fileversion = version;
    return true;
}
bool ff_vive_apef_byte(uint64_t job, uint64_t *v)
{
    *v = avio_r8(ape_input(job)->pb);
    return true;
}
bool ff_vive_apef_word(uint64_t job, uint64_t *v)
{
    *v = avio_rl16(ape_input(job)->pb);
    return true;
}
bool ff_vive_apef_dword(uint64_t job, uint64_t *v)
{
    *v = avio_rl32(ape_input(job)->pb);
    return true;
}
bool ff_vive_apef_ended(uint64_t job, uint64_t *v)
{
    *v = ape_input(job)->pb->eof_reached;
    return true;
}
bool ff_vive_apef_trace(uint64_t *enabled)
{
#ifdef DEBUG
    *enabled = 1;
#else
    *enabled = 0;
#endif
    return true;
}
bool ff_vive_apef_io_size(uint64_t job, uint64_t *v)
{
    *v = avio_size(ape_input(job)->pb);
    return true;
}
bool ff_vive_apef_skip(uint64_t job, uint64_t bytes)
{
    avio_skip(ape_input(job)->pb, bytes);
    return true;
}
bool ff_vive_apef_md5(uint64_t job, uint64_t size)
{
    APEContext *s = ape_private(job);
    if (size > sizeof(s->md5)) return false;
    avio_read(ape_input(job)->pb, s->md5, size);
    return true;
}
bool ff_vive_apef_source_fields(uint64_t job, uint64_t padding, uint64_t audio, uint64_t high)
{
    APEContext *s = ape_private(job);
    s->padding1 = padding;
    s->audiodatalength = audio;
    s->audiodatalength_high = high;
    return true;
}
bool ff_vive_apef_lengths(uint64_t job, uint64_t descriptor, uint64_t header, uint64_t seek,
                          uint64_t wav, uint64_t tail)
{
    APEContext *s = ape_private(job);
    s->descriptorlength = descriptor;
    s->headerlength = header;
    s->seektablelength = seek;
    s->wavheaderlength = wav;
    s->wavtaillength = tail;
    return true;
}
bool ff_vive_apef_fields(uint64_t job, uint64_t level, uint64_t flags,
                         uint64_t blocks, uint64_t final, uint64_t count,
                         uint64_t depth, uint64_t channels, uint64_t rate)
{
    APEContext *s = ape_private(job);
    s->compressiontype = level;
    s->formatflags = flags;
    s->blocksperframe = blocks;
    s->finalframeblocks = final;
    s->totalframes = count;
    s->bps = depth;
    s->channels = channels;
    s->samplerate = rate;
    return true;
}
bool ff_vive_apef_geometry(uint64_t job, uint64_t first, uint64_t total, uint64_t current)
{
    APEContext *s = ape_private(job);
    s->firstframe = first;
    s->totalsamples = total;
    s->currentframe = current;
    return true;
}
bool ff_vive_apef_table_alloc(uint64_t bytes, uint64_t *handle, uint64_t *capacity)
{
    AVBufferRef *ref = av_buffer_alloc(bytes);
    *handle = (uintptr_t)ref;
    *capacity = ref ? ref->size : 0;
    return true;
}
bool ff_vive_apef_table_attach(uint64_t job, uint64_t handle)
{
    APEContext *s = ape_private(job);
    s->frame_storage = (AVBufferRef *)(uintptr_t)handle;
    s->frames = (APEFrame *)s->frame_storage->data;
    return true;
}
bool ff_vive_apef_table_take(uint64_t job, uint64_t *handle)
{
    APEContext *s = ape_private(job);
    *handle = (uintptr_t)s->frame_storage;
    s->frame_storage = NULL;
    s->frames = NULL;
    return true;
}
bool ff_vive_apef_table_release(uint64_t handle)
{
    AVBufferRef *ref = (AVBufferRef *)(uintptr_t)handle;
    av_buffer_unref(&ref);
    return true;
}
bool ff_vive_apef_table_ref(uint64_t job, uint64_t *handle)
{
    *handle = (uintptr_t)ape_private(job)->frame_storage;
    return true;
}
static APEFrame *ape_buffer_entry(uint64_t handle, uint64_t index)
{
    AVBufferRef *ref = (AVBufferRef *)(uintptr_t)handle;
    return ref && index < ref->size / sizeof(APEFrame) ? (APEFrame *)ref->data + index : NULL;
}
bool ff_vive_apef_table_put(uint64_t handle, uint64_t i, uint64_t pos, uint64_t size,
                            uint64_t blocks, uint64_t skip, uint64_t pts)
{
    APEFrame *f = ape_buffer_entry(handle, i);
    if (!f) return false;
    f->pos = pos;
    f->size = size;
    f->nblocks = blocks;
    f->skip = skip;
    f->pts = pts;
    return true;
}
bool ff_vive_apef_table_get(uint64_t handle, uint64_t i, uint64_t *pos, uint64_t *size,
                            uint64_t *blocks, uint64_t *skip, uint64_t *pts)
{
    APEFrame *f = ape_buffer_entry(handle, i);
    if (!f) return false;
    *pos = f->pos;
    *size = f->size;
    *blocks = f->nblocks;
    *skip = f->skip;
    *pts = f->pts;
    return true;
}
bool ff_vive_apef_new_stream(uint64_t job, uint64_t *handle)
{
    *handle = (uintptr_t)avformat_new_stream(ape_input(job), NULL);
    return true;
}
bool ff_vive_apef_stream(uint64_t job, uint64_t handle, uint64_t type, uint64_t codec,
                         uint64_t tag, uint64_t channels, uint64_t rate, uint64_t depth,
                         uint64_t count, uint64_t duration, uint64_t start, uint64_t bits, uint64_t basis)
{
    AVStream *s = (AVStream *)(uintptr_t)handle;
    s->codecpar->codec_type = type;
    s->codecpar->codec_id = codec;
    s->codecpar->codec_tag = tag;
    s->codecpar->ch_layout.nb_channels = channels;
    s->codecpar->sample_rate = rate;
    s->codecpar->bits_per_coded_sample = depth;
    s->nb_frames = count;
    s->start_time = start;
    s->duration = duration;
    avpriv_set_pts_info(s, bits, basis, rate);
    return true;
}
bool ff_vive_apef_extra(uint64_t handle, uint64_t bytes, uint64_t *status)
{
    AVStream *s = (AVStream *)(uintptr_t)handle;
    *status = ff_alloc_extradata(s->codecpar, bytes);
    return true;
}
bool ff_vive_apef_cookie(uint64_t handle, uint64_t version, uint64_t level, uint64_t flags)
{
    AVCodecParameters *c = ((AVStream *)(uintptr_t)handle)->codecpar;
    return vive_ape_header_cookie(c->extradata, c->extradata_size, version, level, flags);
}
bool ff_vive_apef_add_index(uint64_t raw, uint64_t pos, uint64_t pts, uint64_t size, uint64_t distance, uint64_t flags)
{
    AVStream *s = (AVStream *)(uintptr_t)raw;
    av_add_index_entry(s, pos, pts, size, distance, flags);
    return true;
}
bool ff_vive_apef_debug(uint64_t job)
{
    ape_dumpinfo(ape_input(job), ape_private(job));
    return true;
}
bool ff_vive_apef_seek_mode(uint64_t job, uint64_t *mode)
{
    *mode = ape_input(job)->pb->seekable;
    return true;
}
bool ff_vive_apef_tags(uint64_t job)
{
    ff_ape_parse_tag(ape_input(job));
    return true;
}
bool ff_vive_apef_rewind(uint64_t job, uint64_t pos)
{
    avio_seek(ape_input(job)->pb, pos, SEEK_SET);
    return true;
}
bool ff_vive_apef_log(uint64_t job, uint64_t event, uint64_t value, uint64_t other)
{
    AVFormatContext *s = ape_input(job);
    int version = (int16_t)value;
    switch (event) {
    case 0: av_log(s, AV_LOG_ERROR,"No frames in the file!\n"); break;
    case 1: av_log(s, AV_LOG_ERROR,"Too many frames: %"PRIu32"\n",(uint32_t)value); break;
    case 2: av_log(s, AV_LOG_ERROR,"Number of seek entries is less than number of frames: %zu vs. %"PRIu32"\n",(size_t)value,(uint32_t)other); break;
    case 3: av_log(s, AV_LOG_ERROR,"seektable truncated\n"); break;
    case 4: av_log(s, AV_LOG_ERROR,"bittable truncated\n"); break;
    case 5: av_log(s, AV_LOG_VERBOSE,"Decoding file - v%d.%02d, compression level %"PRIu16"\n",version/1000,version%1000/10,(uint16_t)other); break;
    case 7: ff_dlog(s,"seektable: %8d   %"PRIu32"\n",(int)value,(uint32_t)other); break;
    case 8: ff_dlog(s,"bittable: %2d\n",(int)value); break;
    case 6: av_log(s, AV_LOG_ERROR,"Unsupported file version - %d.%02d\n",version/1000,version%1000/10); break;
    }
    return true;
}
static int ape_read_header(AVFormatContext *s)
{
    APEFormatJob job = { s, NULL };
    uint64_t status;
    return vive_ape_read_header((uintptr_t)&job, sizeof(APEFrame), AVMEDIA_TYPE_AUDIO, AV_CODEC_ID_APE,
                                AVERROR(EINVAL), AVERROR_INVALIDDATA, AVERROR_PATCHWELCOME,
                                AVERROR(ENOMEM), AVERROR_EXTERNAL, &status) ? (int)status : AVERROR_EXTERNAL;
}
static int ape_read_close(AVFormatContext *s)
{
    APEFormatJob job = { s, NULL };
    return vive_ape_close_frames((uintptr_t)&job) ? 0 : AVERROR_EXTERNAL;
}
