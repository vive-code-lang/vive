/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool AAC_INPUT(open_stream)(uint64_t h)
{
    AACInput *r = (AACInput *)(uintptr_t)h;
    r->stream = avformat_new_stream(r->s, NULL);
    if (!r->stream)
        return false;
    r->stream->codecpar->codec_type = AVMEDIA_TYPE_AUDIO;
    r->stream->codecpar->codec_id = ffifmt(r->s->iformat)->raw_codec_id;
    ffstream(r->stream)->need_parsing = AVSTREAM_PARSE_FULL_RAW;
    return true;
}

bool AAC_INPUT(clock)(uint64_t h, uint64_t bits, uint64_t rate)
{
    AACInput *r = (AACInput *)(uintptr_t)h;
    avpriv_set_pts_info(r->stream, bits, 1, rate);
    return true;
}
