/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct {
    AVFormatContext *ctx;
    AVDeviceInfoList *list;
    DIR *directory;
    struct dirent *entry;
    struct v4l2_capability cap;
    char path[256];
    AVDeviceInfo *candidate;
} V4SourceList;

static V4SourceList *v4_list(uint64_t job) { return (void *)(uintptr_t)job; }

bool ff_vctrl_opendir(uint64_t h, uint64_t *code)
{
    V4SourceList *l = v4_list(h);
    l->directory = opendir("/dev");
    *code = l->directory ? 0 : AVERROR(errno);
    return true;
}
bool ff_vctrl_closedir(uint64_t h) { closedir(v4_list(h)->directory); return true; }

bool ff_vctrl_next_name(uint64_t h, uint64_t *present, uint64_t *eligible)
{
    V4SourceList *l = v4_list(h);
    l->entry = readdir(l->directory);
    *present = l->entry != NULL; *eligible = 0;
    if (!l->entry) return true;
    const char *name = l->entry->d_name;
    *eligible = v4l2_is_v4l_dev(name);
    return true;
}

bool ff_vctrl_device_path(uint64_t h, uint64_t *code)
{
    V4SourceList *l = v4_list(h);
    int size = snprintf(l->path, sizeof(l->path), "/dev/%s", l->entry->d_name);
    *code = size >= sizeof(l->path) ? AVERROR(ENOSYS) : 0;
    return true;
}
bool ff_vctrl_list_device(uint64_t h, uint64_t *fd)
{
    V4SourceList *l = v4_list(h);
    *fd = device_open(l->ctx, l->path);
    return true;
}

bool ff_vctrl_card(uint64_t h, uint64_t fd, uint64_t *code)
{
    V4SourceList *l = v4_list(h);
    struct video_data *s = l->ctx->priv_data;
    *code = s->ioctl_f(fd, VIDIOC_QUERYCAP, &l->cap) < 0 ? AVERROR(errno) : 0;
    return true;
}

bool ff_vctrl_alloc(uint64_t h, uint64_t *ok)
{
    V4SourceList *l = v4_list(h);
    l->candidate = av_mallocz(sizeof(*l->candidate));
    *ok = l->candidate != NULL;
    return true;
}

bool ff_vctrl_describe(uint64_t h, uint64_t *ok)
{
    V4SourceList *l = v4_list(h);
    l->candidate->device_name = av_strdup(l->path);
    l->candidate->device_description = av_strndup((const char *)l->cap.card, sizeof(l->cap.card));
    *ok = l->candidate->device_name && l->candidate->device_description;
    return true;
}

bool ff_vctrl_append(uint64_t h, uint64_t *code)
{
    V4SourceList *l = v4_list(h);
    *code = av_dynarray_add_nofree(&l->list->devices, &l->list->nb_devices, l->candidate);
    if (!*code) l->candidate = NULL;
    return true;
}

bool ff_vctrl_free(uint64_t h)
{
    V4SourceList *l = v4_list(h);
    av_freep(&l->candidate->device_name);
    av_freep(&l->candidate->device_description);
    av_freep(&l->candidate);
    return true;
}

bool ff_vctrl_list_close(uint64_t h, uint64_t fd)
{
    struct video_data *s = v4_list(h)->ctx->priv_data;
    s->close_f(fd);
    return true;
}

static int v4l2_get_device_list(AVFormatContext *ctx, AVDeviceInfoList *list)
{
    V4SourceList l = {.ctx = ctx, .list = list};
    uint64_t ret;
    if (!list) return AVERROR(EINVAL);
    return vive_v4ctrl_list((uintptr_t)&l, AVERROR(ENOMEM), &ret) ? (int)ret : AVERROR_BUG;
}
