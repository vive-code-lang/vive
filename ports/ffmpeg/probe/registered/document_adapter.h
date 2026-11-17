/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct FFProbeDocument { AVTextFormatContext **format; AVTextWriterContext **writer; } FFProbeDocument;
static FFProbeDocument *probe_document(uint64_t io) { return (FFProbeDocument *)(uintptr_t)io; }
#define FFPROBE_DOCUMENT_NODE(entry, procedure)                                  \
bool entry(uint64_t io) { procedure(*probe_document(io)->format); return true; }
FFPROBE_DOCUMENT_NODE(ff_vive_document_version, ffprobe_show_program_version)
FFPROBE_DOCUMENT_NODE(ff_vive_document_libraries, ffprobe_show_library_versions)
FFPROBE_DOCUMENT_NODE(ff_vive_document_pixels, ffprobe_show_pixel_formats)
#undef FFPROBE_DOCUMENT_NODE

bool ff_vive_document_input(uint64_t io, uint64_t *status)
{ *status=(int64_t)probe_file(*probe_document(io)->format, input_filename, print_input_filename); return true; }
bool ff_vive_document_error(uint64_t io, uint64_t status)
{ show_error(*probe_document(io)->format, (int64_t)status); return true; }
bool ff_vive_document_missing(uint64_t io)
{
    show_usage();
    av_log(NULL, AV_LOG_ERROR, "You have to specify one input file.\n");
    av_log(NULL, AV_LOG_ERROR, "Use -h to get full help or, even better, run 'man %s'.\n", program_name);
    return true;
}
bool ff_vive_document_xml(uint64_t io)
{ (*probe_document(io)->format)->string_validation_utf8_flags |= AV_UTF8_FLAG_EXCLUDE_XML_INVALID_CONTROL_CODES; return true; }
bool ff_vive_document_close_writer(uint64_t io, uint64_t *status)
{ *status=(int64_t)avtextwriter_context_close(probe_document(io)->writer); return true; }
bool ff_vive_document_close_formatter(uint64_t io, uint64_t *status)
{ *status=(int64_t)avtext_context_close(probe_document(io)->format); return true; }
bool ff_vive_document_close_error(uint64_t status, uint64_t formatter)
{
    av_log(NULL, AV_LOG_ERROR, "Writing output failed (closing %s): %s\n", formatter ? "formatter" : "writer",
           av_err2str((int64_t)status));
    return true;
}
