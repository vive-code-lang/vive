/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* FFmpeg fftools/graph/graphprint.c, Copyright (c) 2018-2025 softworkz. */
#include "vive_ffmpeg_graph_report.h"

static GraphPrintContext *fftop_writer(uint64_t printer)
{
    return (GraphPrintContext *)(uintptr_t)printer;
}

bool fftop_section_end(uint64_t printer)
{
    avtext_print_section_footer(fftop_writer(printer)->tfc);
    return true;
}

bool fftop_graph_fields(uint64_t printer, uint64_t graph, uint64_t *inputs, uint64_t *outputs)
{
    GraphPrintContext *gpc = fftop_writer(printer);
    AVTextFormatContext *tfc = gpc->tfc;
    const FilterGraph *fg = (const FilterGraph *)(uintptr_t)graph;
    print_int("graph_index", fg->index);
    print_fmt("name", "Graph %d.%d", gpc->id_prefix_num, fg->index);
    print_fmt("id", "Graph_%d_%d", gpc->id_prefix_num, fg->index);
    print_str("description", fg->graph_desc);
    *inputs = fg->nb_inputs;
    *outputs = fg->nb_outputs;
    return true;
}

bool fftop_begin_endpoints(uint64_t printer, uint64_t output)
{
    print_section_header_id(fftop_writer(printer), output ? SECTION_ID_GRAPH_OUTPUTS : SECTION_ID_GRAPH_INPUTS,
                            output ? "Output_File" : "Input_File", 0);
    return true;
}

bool fftop_endpoint_at(uint64_t graph, uint64_t output, uint64_t index, uint64_t *number,
                       uint64_t *media, uint64_t *label, uint64_t *name, uint64_t *filter)
{
    const FilterGraph *fg = (const FilterGraph *)(uintptr_t)graph;
    if (output) {
        const OutputFilter *port = fg->outputs[index];
        *number = port->index;
        *media = port->type;
        *label = (uintptr_t)port->linklabel;
        *name = (uintptr_t)port->output_name;
        *filter = (uintptr_t)port->filter;
    } else {
        const InputFilter *port = fg->inputs[index];
        *number = port->index;
        *media = port->type;
        *label = (uintptr_t)port->linklabel;
        *name = (uintptr_t)port->input_name;
        *filter = (uintptr_t)port->filter;
    }
    return true;
}

bool fftop_begin_endpoint(uint64_t printer, uint64_t output, uint64_t number)
{
    AVTextFormatContext *tfc = fftop_writer(printer)->tfc;
    avtext_print_section_header(tfc, NULL, output ? SECTION_ID_GRAPH_OUTPUT : SECTION_ID_GRAPH_INPUT);
    print_int(output ? "output_index" : "input_index", (int64_t)number);
    return true;
}

bool fftop_output_name(uint64_t printer, uint64_t name)
{
    avtext_print_string(fftop_writer(printer)->tfc, "name", (const char *)(uintptr_t)name, 0);
    return true;
}

bool fftop_label(uint64_t printer, uint64_t label)
{
    avtext_print_string(fftop_writer(printer)->tfc, "link_label", (const char *)(uintptr_t)label, 0);
    return true;
}

bool fftop_endpoint_filter(uint64_t printer, uint64_t filter, uint64_t *name)
{
    const AVFilterContext *f = (const AVFilterContext *)(uintptr_t)filter;
    GraphPrintContext *gpc = fftop_writer(printer);
    print_sanizied_id(gpc, "filter_id", f->name, 0);
    avtext_print_string(gpc->tfc, "filter_name", f->filter->name, 0);
    *name = (uintptr_t)f->name;
    return true;
}

bool fftop_media(uint64_t printer, uint64_t media)
{
    avtext_print_string(fftop_writer(printer)->tfc, "media_type", av_get_media_type_string((int)media), 0);
    return true;
}

bool fftop_remember(uint64_t map, uint64_t name, uint64_t value, uint64_t *updated)
{
    AVDictionary *dict = (AVDictionary *)(uintptr_t)map;
    av_dict_set(&dict, (const char *)(uintptr_t)name, (const char *)(uintptr_t)value, 0);
    *updated = (uintptr_t)dict;
    return true;
}

bool fftop_lookup(uint64_t map, uint64_t name, uint64_t *value)
{
    const AVDictionaryEntry *e = av_dict_get((const AVDictionary *)(uintptr_t)map,
                                             (const char *)(uintptr_t)name, NULL, 0);
    *value = e ? (uintptr_t)e->value : 0;
    return true;
}

bool fftop_forget(uint64_t map)
{
    AVDictionary *dict = (AVDictionary *)(uintptr_t)map;
    av_dict_free(&dict);
    return true;
}

bool fftop_begin_filters(uint64_t printer, uint64_t graph, uint64_t *id, uint64_t *diagram,
                         uint64_t *skip_buffers)
{
    GraphPrintContext *gpc = fftop_writer(printer);
    const FilterGraph *fg = (const FilterGraph *)(uintptr_t)graph;
    char *name = av_asprintf("Graph_%d_%d", gpc->id_prefix_num, fg->index);
    AVTextFormatSectionContext section = { .context_id = name };
    avtext_print_section_header(gpc->tfc, &section, SECTION_ID_FILTERS);
    *id = (uintptr_t)name;
    *diagram = gpc->is_diagram;
    *skip_buffers = gpc->skip_buffer_filters;
    return true;
}

bool fftop_diagram_fields(uint64_t printer, uint64_t graph, uint64_t id)
{
    GraphPrintContext *gpc = fftop_writer(printer);
    AVTextFormatContext *tfc = gpc->tfc;
    const FilterGraph *fg = (const FilterGraph *)(uintptr_t)graph;
    print_fmt("name", "Graph %d.%d", gpc->id_prefix_num, fg->index);
    print_str("description", fg->graph_desc);
    print_str("id", (const char *)(uintptr_t)id);
    return true;
}

bool fftop_free_id(uint64_t id)
{
    av_free((void *)(uintptr_t)id);
    return true;
}

bool fftop_filter_count(uint64_t graph, uint64_t *count)
{
    *count = ((const AVFilterGraph *)(uintptr_t)graph)->nb_filters;
    return true;
}

bool fftop_filter_at(uint64_t graph, uint64_t index, uint64_t *filter, uint64_t *name)
{
    const AVFilterContext *f = ((const AVFilterGraph *)(uintptr_t)graph)->filters[index];
    *filter = (uintptr_t)f;
    *name = (uintptr_t)f->name;
    return true;
}

bool fftop_begin_filter(uint64_t printer, uint64_t filter, uint64_t *descriptor,
                        uint64_t *inputs, uint64_t *outputs, uint64_t *device, uint64_t *extra)
{
    const AVFilterContext *f = (const AVFilterContext *)(uintptr_t)filter;
    print_section_header_id(fftop_writer(printer), SECTION_ID_FILTER, f->name, 0);
    *descriptor = (uintptr_t)f->filter;
    *inputs = f->nb_inputs;
    *outputs = f->nb_outputs;
    *device = (uintptr_t)f->hw_device_ctx;
    *extra = f->extra_hw_frames;
    return true;
}

bool fftop_filter_fields(uint64_t printer, uint64_t filter, uint64_t descriptor)
{
    GraphPrintContext *gpc = fftop_writer(printer);
    AVTextFormatContext *tfc = gpc->tfc;
    const AVFilterContext *f = (const AVFilterContext *)(uintptr_t)filter;
    const AVFilter *desc = (const AVFilter *)(uintptr_t)descriptor;
    print_str("filter_name", desc->name);
    print_str_opt("description", desc->description);
    print_int_opt("nb_inputs", f->nb_inputs);
    print_int_opt("nb_outputs", f->nb_outputs);
    return true;
}

bool fftop_hardware(uint64_t printer, uint64_t device)
{
    const AVBufferRef *ref = (const AVBufferRef *)(uintptr_t)device;
    print_hwdevicecontext(fftop_writer(printer), (const AVHWDeviceContext *)ref->data);
    return true;
}

bool fftop_extra(uint64_t printer, uint64_t extra)
{
    avtext_print_integer(fftop_writer(printer)->tfc, "extra_hw_frames", (int64_t)extra, 0);
    return true;
}

bool fftop_begin_pads(uint64_t printer, uint64_t output)
{
    avtext_print_section_header(fftop_writer(printer)->tfc, NULL,
                                output ? SECTION_ID_FILTER_OUTPUTS : SECTION_ID_FILTER_INPUTS);
    return true;
}

bool fftop_pad_at(uint64_t filter, uint64_t output, uint64_t index, uint64_t *link,
                  uint64_t *peer, uint64_t *local_pad, uint64_t *other_pad)
{
    const AVFilterContext *f = (const AVFilterContext *)(uintptr_t)filter;
    const AVFilterLink *l = output ? f->outputs[index] : f->inputs[index];
    *link = (uintptr_t)l;
    *peer = (uintptr_t)(output ? l->dst->name : l->src->name);
    *local_pad = (uintptr_t)(output ? l->srcpad : l->dstpad);
    *other_pad = (uintptr_t)(output ? l->dstpad : l->srcpad);
    return true;
}

bool fftop_begin_pad(uint64_t printer, uint64_t output, uint64_t link)
{
    const AVFilterLink *l = (const AVFilterLink *)(uintptr_t)link;
    AVTextFormatSectionContext section = { .context_type = av_get_media_type_string(l->type) };
    avtext_print_section_header(fftop_writer(printer)->tfc, &section,
                               output ? SECTION_ID_FILTER_OUTPUT : SECTION_ID_FILTER_INPUT);
    return true;
}

static const char *fftop_pad_name(uint64_t pad)
{
    return pad ? avfilter_pad_get_name((const AVFilterPad *)(uintptr_t)pad, 0) : "pad";
}

bool fftop_pad_index(uint64_t printer, uint64_t output, uint64_t index, uint64_t pad)
{
    GraphPrintContext *gpc = fftop_writer(printer);
    AVTextFormatContext *tfc = gpc->tfc;
    print_int_opt(output ? "output_index" : "input_index", index);
    print_str_opt("pad_name", fftop_pad_name(pad));
    return true;
}

bool fftop_mapped_peer(uint64_t printer, uint64_t output, uint64_t value)
{
    char buf[256];
    snprintf(buf, sizeof(buf), "%s_%s", output ? "out" : "in", (const char *)(uintptr_t)value);
    print_sanizied_id(fftop_writer(printer), output ? "dest_filter_id" : "source_filter_id", buf, 1);
    return true;
}

bool fftop_graph_peer(uint64_t printer, uint64_t output, uint64_t peer)
{
    print_sanizied_id(fftop_writer(printer), output ? "dest_filter_id" : "source_filter_id",
                      (const char *)(uintptr_t)peer, 0);
    return true;
}

bool fftop_pad_fields(uint64_t printer, uint64_t output, uint64_t other_pad, uint64_t filter)
{
    GraphPrintContext *gpc = fftop_writer(printer);
    AVTextFormatContext *tfc = gpc->tfc;
    const AVFilterContext *f = (const AVFilterContext *)(uintptr_t)filter;
    print_str_opt(output ? "dest_pad_name" : "source_pad_name", fftop_pad_name(other_pad));
    print_id("filter_id", f->name);
    return true;
}

bool fftop_render_link(uint64_t printer, uint64_t link)
{
    print_link(fftop_writer(printer), (AVFilterLink *)(uintptr_t)link);
    return true;
}
