/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked filter graph. */

bool vfg_graph_count(uint64_t *n)
{
    *n = nb_filtergraphs;
    return true;
}

bool vfg_graph_at(uint64_t i, uint64_t *fg)
{
    *fg = (uintptr_t)filtergraphs[i];
    return true;
}

bool vfg_pads(uint64_t fg, uint64_t *ins, uint64_t *outs)
{
    FilterGraph *g = (FilterGraph *)(uintptr_t)fg;
    *ins = g->nb_inputs;
    *outs = g->nb_outputs;
    return true;
}

bool vfg_input_at(uint64_t fg, uint64_t i, uint64_t *input, uint64_t *bound)
{
    InputFilter *f = ((FilterGraph *)(uintptr_t)fg)->inputs[i];
    *input = (uintptr_t)f;
    *bound = ifp_from_ifilter(f)->bound;
    return true;
}

bool vfg_out_at(uint64_t fg, uint64_t i, uint64_t *output, uint64_t *bound, uint64_t *needed)
{
    OutputFilter *f = ((FilterGraph *)(uintptr_t)fg)->outputs[i];
    *output = (uintptr_t)f;
    *bound = f->bound;
    *needed = ofp_from_ofilter(f)->needed;
    return true;
}

bool vfg_input_label(uint64_t input, uint64_t *label, uint64_t *decoder, uint64_t *type)
{
    InputFilter *f = (InputFilter *)(uintptr_t)input;
    *label = (uintptr_t)f->linklabel;
    *decoder = f->linklabel && !strncmp(f->linklabel, "dec:", 4);
    *type = f->type;
    return true;
}

bool vfg_label_matches(uint64_t output, uint64_t label, uint64_t *match)
{
    OutputFilter *f = (OutputFilter *)(uintptr_t)output;
    *match = f->linklabel && !strcmp(f->linklabel, (const char *)(uintptr_t)label);
    return true;
}

bool vfg_needed(uint64_t output)
{
    ofp_from_ofilter((OutputFilter *)(uintptr_t)output)->needed = 1;
    return true;
}

bool vfg_is_internal(uint64_t fg, uint64_t *yes)
{
    *yes = ((FilterGraph *)(uintptr_t)fg)->is_internal;
    return true;
}

bool vfg_remove_graph(uint64_t i)
{
    FilterGraphPriv *p = fgp_from_fg(filtergraphs[i]);
    sch_remove_filtergraph(p->sch, p->sch_idx);
    fg_free(&filtergraphs[i]);
    if (--nb_filtergraphs > 0)
        memmove(&filtergraphs[i], &filtergraphs[i + 1], (nb_filtergraphs - i) * sizeof(*filtergraphs));
    return true;
}

bool vfg_bind_all(uint64_t fg, uint64_t commit, uint64_t *code)
{
    *code = bind_inputs((FilterGraph *)(uintptr_t)fg, commit);
    return true;
}

bool vfg_resolve(uint64_t fg, uint64_t input, uint64_t commit, uint64_t *code)
{
    *code = fg_complex_bind_input((FilterGraph *)(uintptr_t)fg, (InputFilter *)(uintptr_t)input, commit);
    return true;
}

bool vfg_bind_graph(uint64_t input, uint64_t graph, uint64_t output, uint64_t *code)
{
    *code = ifilter_bind_fg(ifp_from_ifilter((InputFilter *)(uintptr_t)input), (FilterGraph *)(uintptr_t)graph, output);
    return true;
}

bool vfg_bind_decoder(uint64_t ctx, uint64_t input, uint64_t index, uint64_t *code)
{
    *code = ifilter_bind_dec(ifp_from_ifilter((InputFilter *)(uintptr_t)input), decoders[index], &((VFGResolve *)(uintptr_t)ctx)->view);
    return true;
}

bool vfg_bind_stream(uint64_t ctx, uint64_t input, uint64_t ist, uint64_t *code)
{
    *code = ifilter_bind_ist((InputFilter *)(uintptr_t)input, (InputStream *)(uintptr_t)ist, &((VFGResolve *)(uintptr_t)ctx)->view);
    return true;
}

bool vfg_decoder_count(uint64_t *n)
{
    *n = nb_decoders;
    return true;
}

bool vfg_file_count(uint64_t *n)
{
    *n = nb_input_files;
    return true;
}

bool vfg_parse_index(uint64_t ctx, uint64_t label, uint64_t offset, uint64_t *index)
{
    *index = (int)strtol((const char *)(uintptr_t)label + offset, &((VFGResolve *)(uintptr_t)ctx)->rest, 0);
    return true;
}

bool vfg_parse_view(uint64_t ctx, uint64_t from_stream, uint64_t *code)
{
    VFGResolve *c = (VFGResolve *)(uintptr_t)ctx;
    const char *spec = from_stream ? (c->stream.remainder ? c->stream.remainder : "") :
                                     (*c->rest == ':' ? c->rest + 1 : c->rest);
    *code = view_specifier_parse(&spec, &c->view);
    return true;
}

bool vfg_parse_spec(uint64_t ctx, uint64_t fg, uint64_t *code)
{
    VFGResolve *c = (VFGResolve *)(uintptr_t)ctx;
    *code = stream_specifier_parse(&c->stream, *c->rest == ':' ? c->rest + 1 : c->rest, 1, (void *)(uintptr_t)fg);
    return true;
}

bool vfg_uninit_spec(uint64_t ctx)
{
    stream_specifier_uninit(&((VFGResolve *)(uintptr_t)ctx)->stream);
    return true;
}

bool vfg_stream_count(uint64_t file, uint64_t *n)
{
    *n = input_files[file]->ctx->nb_streams;
    return true;
}

bool vfg_stream_type(uint64_t file, uint64_t i, uint64_t *type)
{
    *type = input_files[file]->ctx->streams[i]->codecpar->codec_type;
    return true;
}

bool vfg_stream_matches(uint64_t ctx, uint64_t fg, uint64_t file, uint64_t i, uint64_t *yes)
{
    AVFormatContext *s = input_files[file]->ctx;
    *yes = stream_specifier_match(&((VFGResolve *)(uintptr_t)ctx)->stream, s, s->streams[i], (void *)(uintptr_t)fg);
    return true;
}

bool vfg_stream_at(uint64_t file, uint64_t i, uint64_t *ist)
{
    *ist = (uintptr_t)input_files[file]->streams[input_files[file]->ctx->streams[i]->index];
    return true;
}

bool vfg_unused_stream(uint64_t media, uint64_t *ist)
{
    *ist = (uintptr_t)ist_find_unused(media);
    return true;
}

bool vfg_binding_message(uint64_t fg, uint64_t input, uint64_t event, uint64_t a, uint64_t b)
{
    FilterGraph *g = (FilterGraph *)(uintptr_t)fg;
    InputFilter *f = (InputFilter *)(uintptr_t)input;
    switch (event) {
    case 0:
        av_log(g, AV_LOG_ERROR, "Invalid decoder index %d in filtergraph description %s\n", (int)a, g->graph_desc);
        break;
    case 1:
        av_log(g, AV_LOG_ERROR, "Error binding a decoder to filtergraph input %s\n", f->name);
        break;
    case 2:
        if (f->linklabel)
            av_log(g, AV_LOG_VERBOSE, "Binding input with label '%s' to filtergraph output %d:%d\n", f->linklabel, (int)a, (int)b);
        else
            av_log(g, AV_LOG_VERBOSE, "Binding unlabeled filtergraph input to filtergraph output %d:%d\n", (int)a, (int)b);
        break;
    case 3:
        if (f->linklabel)
            av_log(g, AV_LOG_ERROR, "Error binding filtergraph input %s\n", f->linklabel);
        else
            av_log(g, AV_LOG_ERROR, "Error binding filtergraph input %d:%d\n", (int)a, (int)b);
        break;
    case 4:
        av_log(g, AV_LOG_FATAL, "Invalid file index %d in filtergraph description %s.\n", (int)a, g->graph_desc);
        break;
    case 5:
        av_log(g, AV_LOG_ERROR, "Invalid stream specifier: %s\n", ((VFGResolve *)(uintptr_t)a)->rest);
        break;
    case 6:
        av_log(g, AV_LOG_FATAL, "Stream specifier '%s' in filtergraph description %s matches no streams.\n",
               ((VFGResolve *)(uintptr_t)a)->rest, g->graph_desc);
        break;
    case 7:
        av_log(g, AV_LOG_FATAL, "Cannot find an unused %s input stream to feed the unlabeled input pad %s.\n",
               av_get_media_type_string(f->type), f->name);
        break;
    case 8: {
        InputStream *ist = (InputStream *)(uintptr_t)a;
        if (f->linklabel)
            av_log(g, AV_LOG_VERBOSE, "Binding input with label '%s' to input stream %d:%d\n", f->linklabel, ist->file->index, ist->index);
        else
            av_log(g, AV_LOG_VERBOSE, "Binding unlabeled input %d to input stream %d:%d\n", f->index, ist->file->index, ist->index);
        break;
    }
    default:
        av_log(g, AV_LOG_ERROR, "Error binding an input stream to complex filtergraph input %s.\n", f->name);
    }
    return true;
}

bool vfg_unconnected(uint64_t fg, uint64_t output, uint64_t i, uint64_t internal)
{
    FilterGraph *g = (FilterGraph *)(uintptr_t)fg;
    OutputFilter *f = (OutputFilter *)(uintptr_t)output;
    const char *label = f->linklabel ? (const char *)f->linklabel : "unlabeled";
    if (internal)
        av_log(g, AV_LOG_DEBUG, "Internal filter '%s' has output %d (%s) unconnected. Removing graph\n", f->name, (int)i, label);
    else
        av_log(g, AV_LOG_FATAL, "Filter '%s' has output %d (%s) unconnected\n", f->name, (int)i, label);
    return true;
}
