/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Included after the CAF header reader's AVIO and temporary-storage definitions. */
bool ff_vive_cafm_stream(uint64_t job, uint64_t *codec, uint64_t *channels, uint64_t *rate,
                         uint64_t *padding, uint64_t *extra)
{
    const AVCodecParameters *p = caf_input(job)->stream->codecpar;
    *codec = p->codec_id;
    *channels = p->ch_layout.nb_channels;
    *rate = p->sample_rate;
    *padding = p->initial_padding;
    *extra = !!p->extradata;
    return true;
}

bool ff_vive_cafm_ids(uint64_t *aac, uint64_t *alac, uint64_t *flac, uint64_t *opus)
{
    *aac = AV_CODEC_ID_AAC;
    *alac = AV_CODEC_ID_ALAC;
    *flac = AV_CODEC_ID_FLAC;
    *opus = AV_CODEC_ID_OPUS;
    return true;
}

bool ff_vive_cafm_esds(uint64_t job)
{
    CafInput *in = caf_input(job);
    ff_mov_read_esds(in->format, in->format->pb);
    return true;
}

bool ff_vive_cafm_preamble(uint64_t job, uint64_t *status, uint64_t *signature)
{
    CafInput *in = caf_input(job);
    *status = ffio_read_size(in->format->pb, in->preamble, sizeof(in->preamble));
    *signature = AV_RB64(in->preamble + 4);
    return true;
}

bool ff_vive_cafm_alloc(uint64_t job, uint64_t size, uint64_t *status)
{
    *status = ff_alloc_extradata(caf_input(job)->stream->codecpar, size);
    return true;
}

bool ff_vive_cafm_release(uint64_t job)
{
    av_freep(&caf_input(job)->stream->codecpar->extradata);
    return true;
}

bool ff_vive_cafm_read_extra(uint64_t job, uint64_t offset, uint64_t bytes, uint64_t *got)
{
    CafInput *in = caf_input(job);
    *got = avio_read(in->format->pb, in->stream->codecpar->extradata + offset, bytes);
    return true;
}

bool ff_vive_cafm_extra(uint64_t job, uint64_t bytes, uint64_t *status)
{
    CafInput *in = caf_input(job);
    *status = ff_get_extradata(in->format, in->stream->codecpar, in->format->pb, bytes);
    return true;
}

bool ff_vive_cafm_word(uint64_t job, uint64_t *got, uint64_t *word)
{
    uint8_t bytes[4] = {0};
    *got = avio_read(caf_input(job)->format->pb, bytes, sizeof(bytes));
    *word = AV_RB32(bytes);
    return true;
}

bool ff_vive_cafm_alac(uint64_t job)
{
    CafInput *in = caf_input(job);
    AVCodecParameters *p = in->stream->codecpar;
    return vive_caf_metadata_alac_prefix(p->extradata, p->extradata_size, in->preamble, sizeof(in->preamble));
}

bool ff_vive_cafm_opus(uint64_t job, uint64_t channels, uint64_t rate, uint64_t padding)
{
    AVCodecParameters *p = caf_input(job)->stream->codecpar;
    return vive_caf_metadata_opus_extra(p->extradata, p->extradata_size, channels, rate, padding);
}

bool ff_vive_cafm_string(uint64_t job, uint64_t value, uint64_t *present)
{
    CafInput *in = caf_input(job);
    char *text = value ? in->value : in->key;
    avio_get_str(in->format->pb, INT_MAX, text, value ? sizeof(in->value) : sizeof(in->key));
    *present = !!text[0];
    return true;
}

bool ff_vive_cafm_store(uint64_t job)
{
    CafInput *in = caf_input(job);
    av_dict_set(&in->format->metadata, in->key, in->value, 0);
    return true;
}
