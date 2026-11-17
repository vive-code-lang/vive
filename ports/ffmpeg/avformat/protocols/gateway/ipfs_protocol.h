/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_url_gateway.h>

typedef struct GatewayIO {
    URLContext *h;
    const char *url;
    char folder[PATH_MAX], file[PATH_MAX];
    FILE *config;
} GatewayIO;

bool ff_vive_gateway_env(uint64_t name, uint8_t *dst, size_t capacity, uint64_t *present, uint64_t *length)
{
    static const char *const variables[] = { "IPFS_GATEWAY", "IPFS_PATH", "HOME" };
    char *value = getenv_utf8(variables[name]);
    *present = value != NULL;
    *length = value ? av_strlcpy((char *)dst, value, capacity) : 0;
    freeenv_utf8(value);
    return true;
}

bool ff_vive_gateway_stat(const uint8_t *path, size_t length)
{
    struct stat st;
    return stat((const char *)path, &st) == 0;
}

bool ff_vive_gateway_file_open(uint64_t ref, const uint8_t *path, size_t length)
{
    GatewayIO *io = (GatewayIO *)(uintptr_t)ref;
    io->config = avpriv_fopen_utf8((const char *)path, "r");
    return io->config != NULL;
}

bool ff_vive_gateway_file_read(uint64_t ref, uint8_t *dst, size_t capacity, uint64_t *length)
{
    GatewayIO *io = (GatewayIO *)(uintptr_t)ref;
    if (!fgets((char *)dst, capacity - 1, io->config)) return false;
    *length = strlen((const char *)dst);
    return true;
}

bool ff_vive_gateway_file_close(uint64_t ref)
{
    fclose(((GatewayIO *)(uintptr_t)ref)->config);
    return true;
}

bool ff_vive_gateway_notice(uint64_t ref, uint64_t kind)
{
    GatewayIO *io = (GatewayIO *)(uintptr_t)ref;
    static const struct { int level; const char *format; } messages[] = {
        { AV_LOG_WARNING, "Unsupported url %s\n" },
        { AV_LOG_WARNING, "A CID must be provided.\n" },
        { AV_LOG_WARNING, "The -gateway parameter is too long. We allow a max of %zu characters\n" },
        { AV_LOG_DEBUG, "$IPFS_GATEWAY is empty.\n" },
        { AV_LOG_WARNING, "The IPFS_GATEWAY environment variable exceeds the maximum length. We allow a max of %zu characters\n" },
        { AV_LOG_DEBUG, "$IPFS_PATH is empty.\n" },
        { AV_LOG_WARNING, "$HOME appears to be empty.\n" },
        { AV_LOG_WARNING, "The IPFS data path exceeds the max path length (%zu)\n" },
        { AV_LOG_INFO, "Unable to find IPFS folder. We tried:\n- $IPFS_PATH, which was empty.\n- $HOME/.ipfs (full uri: %s) which doesn't exist.\n" },
        { AV_LOG_WARNING, "The IPFS_PATH environment variable exceeds the maximum length. We allow a max of %zu characters\n" },
        { AV_LOG_WARNING, "The IPFS gateway file path exceeds the max path length (%zu)\n" },
        { AV_LOG_WARNING, "The IPFS gateway file (full uri: %s) doesn't exist. Is the gateway enabled?\n" },
        { AV_LOG_WARNING, "Unable to read from file (full uri: %s).\n" },
        { AV_LOG_WARNING, "The IPFS gateway file (full uri: %s) appears to be empty. Is the gateway started?\n" },
        { AV_LOG_ERROR, "IPFS does not appear to be running.\n\nInstalling IPFS locally is recommended to improve performance and reliability, and not share all your activity with a single IPFS gateway.\nThere are multiple options to define this gateway.\n1. Call ffmpeg with a gateway param, without a trailing slash: -gateway <url>.\n2. Define an $IPFS_GATEWAY environment variable with the full HTTP URL to the gateway without trailing forward slash.\n3. Define an $IPFS_PATH environment variable and point it to the IPFS data path - this is typically ~/.ipfs\n" },
        { AV_LOG_WARNING, "The gateway URL didn't start with http:// or https:// and is therefore invalid.\n" },
        { AV_LOG_ERROR, "Failed to compose the URL\n" },
    };
    const int level = messages[kind].level;
    const char *format = messages[kind].format;
    if (kind == 2 || kind == 4 || kind == 7 || kind == 9 || kind == 10)
        av_log(io->h, level, format, (size_t)PATH_MAX);
    else
        av_log(io->h, level, format, kind == 0 ? io->url : kind == 8 ? io->folder : io->file);
    return true;
}

static int translate_ipfs_to_http(URLContext *h, const char *uri, int flags, AVDictionary **options)
{
    GatewayIO io = { .h = h, .url = uri };
    IPFSGatewayContext *c = h->priv_data;
    uint8_t *full;
    uint64_t status, used, named, capacity;
    const size_t length = strlen(uri);
    int ret;
    if (!vive_url_gateway_plan((uintptr_t)&io, (const uint8_t *)uri, length, (const uint8_t *)c->gateway,
                               c->gateway ? strlen(c->gateway) : 0, c->gateway != NULL,
                               (uint8_t *)c->gateway_buffer, sizeof(c->gateway_buffer), (uint8_t *)io.folder,
                               sizeof(io.folder), (uint8_t *)io.file, sizeof(io.file), AVERROR(EINVAL),
                               AVERROR(EILSEQ), AVERROR(ENOMEM), &status, &used, &named, &capacity)) return AVERROR_BUG;
    if (status) return (int)status;
    full = av_malloc(capacity);
    if (!full) {
        ff_vive_gateway_notice((uintptr_t)&io, 16);
        return AVERROR(ENOMEM);
    }
    if (vive_url_gateway_render((const uint8_t *)c->gateway_buffer, used, (const uint8_t *)uri, length,
                                named, full, capacity)) {
        ret = ffurl_open_whitelist(&c->inner, (const char *)full, flags, &h->interrupt_callback, options,
                                   h->protocol_whitelist, h->protocol_blacklist, h);
        if (ret < 0) av_log(h, AV_LOG_WARNING, "Unable to open resource: %s\n", full);
    } else {
        ret = AVERROR_BUG;
    }
    av_free(full);
    return ret;
}
