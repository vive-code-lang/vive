/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct FFGraphReport {
    AVBPrint *target;
    const AVTextFormatter *formatter;
    AVTextFormatContext *format;
    AVTextWriterContext *writer;
    GraphPrintContext *printer;
    AVIOContext *io;
    FilterGraph *fg;
    AVFilterGraph *graph;
    FilterGraph **graphs;
    InputFile **inputs;
    OutputFile **outputs;
    int nb_inputs, nb_outputs;
} FFGraphReport;

static FFGraphReport *fgdoc(uint64_t job) { return (FFGraphReport *)(uintptr_t)job; }

bool ffgraph_doc_begin_buffer(uint64_t job)
{
    av_bprint_init(fgdoc(job)->target, 0, AV_BPRINT_SIZE_UNLIMITED);
    return true;
}
bool ffgraph_doc_names(uint64_t *configured, uint64_t *fallback)
{
    *configured = (uintptr_t)print_graphs_format;
    *fallback = (uintptr_t)"json";
    return true;
}
bool ffgraph_doc_find(uint64_t job, uint64_t name, uint64_t *found)
{
    FFGraphReport *j = fgdoc(job);
    j->formatter = avtext_get_formatter_by_name((const char *)(uintptr_t)name);
    *found = !!j->formatter;
    return true;
}
bool ffgraph_doc_writer(uint64_t job, uint64_t *status)
{
    FFGraphReport *j = fgdoc(job);
    *status = avtextwriter_create_buffer(&j->writer, j->target);
    return true;
}
bool ffgraph_doc_formatter(uint64_t job, uint64_t name, uint64_t *status)
{
    FFGraphReport *j = fgdoc(job);
    const char *args = strchr((const char *)(uintptr_t)name, '=');
    AVTextFormatOptions settings = { .show_optional_fields = -1 };
    *status = avtext_context_open(&j->format, j->formatter, j->writer, args ? args + 1 : NULL,
                                  sections, FF_ARRAY_ELEMS(sections), settings, NULL);
    return true;
}
bool ffgraph_doc_allocate(uint64_t job, uint64_t *present)
{
    FFGraphReport *j = fgdoc(job);
    j->printer = av_mallocz(sizeof(*j->printer));
    *present = !!j->printer;
    return true;
}
bool ffgraph_doc_mode(uint64_t job, uint64_t *diagram, uint64_t *mermaid, uint64_t *html)
{
    FFGraphReport *j = fgdoc(job);
    GraphPrintContext *gpc = j->printer;
    gpc->tfc = j->format;
    gpc->wctx = j->writer;
    av_bprint_init(&gpc->pbuf, 0, AV_BPRINT_SIZE_UNLIMITED);
    gpc->id_prefix_num = atomic_fetch_add(&prefix_num, 1);
    gpc->is_diagram = !!(j->formatter->flags & AV_TEXTFORMAT_FLAG_IS_DIAGRAM_FORMATTER);
    *diagram = gpc->is_diagram;
    *mermaid = !strcmp(j->formatter->name, "mermaid");
    *html = !strcmp(j->formatter->name, "mermaidhtml");
    return true;
}
bool ffgraph_doc_diagram_fields(uint64_t job)
{
    GraphPrintContext *gpc = fgdoc(job)->printer;
    gpc->tfc->opts.show_value_unit = 1;
    gpc->tfc->opts.show_optional_fields = -1;
    gpc->opt_flags = AV_TEXTFORMAT_PRINT_STRING_OPTIONAL;
    gpc->skip_buffer_filters = 1;
    return true;
}
bool ffgraph_doc_style(uint64_t job)
{
    fgdoc(job)->printer->diagram_config.diagram_css = ff_resman_get_string(FF_RESOURCE_GRAPH_CSS);
    return true;
}
bool ffgraph_doc_template(uint64_t job)
{
    fgdoc(job)->printer->diagram_config.html_template = ff_resman_get_string(FF_RESOURCE_GRAPH_HTML);
    return true;
}
bool ffgraph_doc_start_diagram(uint64_t job)
{
    FFGraphReport *j = fgdoc(job);
    av_diagram_init(j->format, &j->printer->diagram_config);
    return true;
}
bool ffgraph_doc_unknown(uint64_t name)
{
    av_log(NULL, AV_LOG_ERROR, "Unknown filter graph output format with name '%s'\n", (const char *)(uintptr_t)name);
    return true;
}
bool ffgraph_doc_writer_error(uint64_t status)
{
    av_log(NULL, AV_LOG_ERROR, "avtextwriter_create_buffer failed. Error code %d\n", (int)status);
    return true;
}
bool ffgraph_doc_owners(uint64_t job, uint64_t *printer, uint64_t *format, uint64_t *writer)
{
    FFGraphReport *j = fgdoc(job);
    *printer = !!j->printer;
    *format = !!j->format;
    *writer = !!j->writer;
    return true;
}
bool ffgraph_doc_close_format(uint64_t job)
{
    avtext_context_close(&fgdoc(job)->format);
    return true;
}
bool ffgraph_doc_close_writer(uint64_t job)
{
    avtextwriter_context_close(&fgdoc(job)->writer);
    return true;
}
bool ffgraph_doc_close_printer(uint64_t job)
{
    FFGraphReport *j = fgdoc(job);
    av_bprint_finalize(&j->printer->pbuf, NULL);
    av_freep(&j->printer);
    return true;
}
bool ffgraph_doc_length(uint64_t job, uint64_t *length)
{
    *length = fgdoc(job)->target->len;
    return true;
}
bool ffgraph_doc_finish_buffer(uint64_t job)
{
    av_bprint_finalize(fgdoc(job)->target, NULL);
    return true;
}
bool ffgraph_doc_begin_section(uint64_t job, uint64_t section)
{
    avtext_print_section_header(fgdoc(job)->format, NULL, section);
    return true;
}
bool ffgraph_doc_end_section(uint64_t job)
{
    avtext_print_section_footer(fgdoc(job)->format);
    return true;
}
bool ffgraph_doc_clear(uint64_t job)
{
    av_bprint_clear(fgdoc(job)->target);
    return true;
}
bool ffgraph_doc_topology(uint64_t job)
{
    FFGraphReport *j = fgdoc(job);
    return vive_ffmpeg_graph_topology((uintptr_t)j->printer, (uintptr_t)j->fg, (uintptr_t)j->graph);
}
bool ffgraph_doc_is_diagram(uint64_t job, uint64_t *diagram)
{
    *diagram = !!fgdoc(job)->printer->is_diagram;
    return true;
}
bool ffgraph_doc_graph(uint64_t job, uint64_t index, uint64_t *buffer)
{
    *buffer = (uintptr_t)&fgdoc(job)->graphs[index]->graph_print_buf;
    return true;
}
bool ffgraph_doc_stream_count(uint64_t job, uint64_t index, uint64_t *streams)
{
    *streams = fgdoc(job)->outputs[index]->nb_streams;
    return true;
}
bool ffgraph_doc_simple(uint64_t job, uint64_t file, uint64_t stream, uint64_t *buffer)
{
    const OutputStream *ost = fgdoc(job)->outputs[file]->streams[stream];
    *buffer = (uintptr_t)(ost->fg_simple ? &ost->fg_simple->graph_print_buf : NULL);
    return true;
}
bool ffgraph_doc_fragment_length(uint64_t buffer, uint64_t *length)
{
    *length = ((AVBPrint *)(uintptr_t)buffer)->len;
    return true;
}
bool ffgraph_doc_consume(uint64_t job, uint64_t buffer)
{
    AVBPrint *b = (AVBPrint *)(uintptr_t)buffer;
    av_bprint_append_data(fgdoc(job)->target, b->str, b->len);
    av_bprint_finalize(b, NULL);
    return true;
}
bool ffgraph_doc_streams(uint64_t job)
{
    FFGraphReport *j = fgdoc(job);
    return vive_ffmpeg_graph_streams((uintptr_t)j->printer, (uintptr_t)j->inputs, j->nb_inputs,
                                     (uintptr_t)j->outputs, j->nb_outputs);
}
bool ffgraph_doc_destinations(uint64_t *file, uint64_t *out, uint64_t *log)
{
    *file = (uintptr_t)print_graphs_file;
    *out = print_graphs_file && !strcmp(print_graphs_file, "-");
    *log = !!print_graphs;
    return true;
}
bool ffgraph_doc_stdout(uint64_t job)
{
    printf("%s", fgdoc(job)->target->str);
    return true;
}
bool ffgraph_doc_open_file(uint64_t job, uint64_t name, uint64_t *status)
{
    *status = avio_open2(&fgdoc(job)->io, (const char *)(uintptr_t)name, AVIO_FLAG_WRITE, NULL, NULL);
    return true;
}
bool ffgraph_doc_span(uint64_t job, uint64_t *length, uint64_t *capacity)
{
    *length = fgdoc(job)->target->len;
    *capacity = fgdoc(job)->target->size;
    return true;
}
bool ffgraph_doc_write(uint64_t job, uint64_t count)
{
    FFGraphReport *j = fgdoc(job);
    avio_write(j->io, (const unsigned char *)j->target->str, count);
    return true;
}
bool ffgraph_doc_close_file(uint64_t job, uint64_t *status)
{
    *status = avio_closep(&fgdoc(job)->io);
    return true;
}
bool ffgraph_doc_io_error(uint64_t name, uint64_t opening, uint64_t code)
{
    if (opening)
        av_log(NULL, AV_LOG_ERROR, "Failed to open graph output file, \"%s\": %s\n",
               (const char *)(uintptr_t)name, av_err2str((int)code));
    else
        av_log(NULL, AV_LOG_ERROR, "Error closing graph output file, loss of information possible: %s\n",
               av_err2str((int)code));
    return true;
}
bool ffgraph_doc_log(uint64_t job)
{
    av_log(NULL, AV_LOG_INFO, "%s    %c", fgdoc(job)->target->str, '\n');
    return true;
}
bool ffgraph_doc_release_resources(void)
{
    ff_resman_uninit();
    return true;
}
