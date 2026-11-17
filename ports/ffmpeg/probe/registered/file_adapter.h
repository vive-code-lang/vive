/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct FFProbeReport {
    AVTextFormatContext *tfc;
    InputFile *input;
} FFProbeReport;

static FFProbeReport *probe_report(uint64_t io) { return (FFProbeReport *)(uintptr_t)io; }

bool ff_vive_probe_match(uint64_t io, uint64_t index, uint64_t *matched)
{
    AVFormatContext *input = probe_report(io)->input->fmt_ctx;
    *matched = (int64_t)avformat_match_stream_specifier(input, input->streams[index], stream_specifier);
    return true;
}

bool ff_vive_probe_select(uint64_t io, uint64_t index, uint64_t selected)
{
    selected_streams[index] = selected;
    if (!selected)
        probe_report(io)->input->fmt_ctx->streams[index]->discard = AVDISCARD_ALL;
    return true;
}

bool ff_vive_probe_start_media(uint64_t io, uint64_t section)
{
    static const SectionID ids[] = { SECTION_ID_ROOT, SECTION_ID_PACKETS, SECTION_ID_FRAMES, SECTION_ID_PACKETS_AND_FRAMES };
    avtext_print_section_header(probe_report(io)->tfc, NULL, ids[section]);
    return true;
}

bool ff_vive_probe_finish_media(uint64_t io)
{ avtext_print_section_footer(probe_report(io)->tfc); return true; }

#define FFPROBE_SECTION_READER(endpoint, function)                          \
bool endpoint(uint64_t io, uint64_t *status)                               \
{                                                                          \
    FFProbeReport *r = probe_report(io);                                    \
    *status = (int64_t)function(r->tfc, r->input);                          \
    return true;                                                           \
}

FFPROBE_SECTION_READER(ff_vive_probe_intervals, read_packets)
FFPROBE_SECTION_READER(ff_vive_probe_programs, show_programs)
FFPROBE_SECTION_READER(ff_vive_probe_groups, show_stream_groups)
FFPROBE_SECTION_READER(ff_vive_probe_streams, show_streams)
FFPROBE_SECTION_READER(ff_vive_probe_chapters, show_chapters)
FFPROBE_SECTION_READER(ff_vive_probe_format, show_format)
#undef FFPROBE_SECTION_READER
