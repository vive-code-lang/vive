/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_ftp_init(uint64_t ref, uint64_t state, uint64_t method, uint64_t pos, uint64_t size)
{
    FTPContext *s = ((FTPSession *)(uintptr_t)ref)->s;
    s->state = (FTPState)state;
    s->listing_method = (FTPListingMethod)method;
    s->position = (int64_t)pos;
    s->filesize = (int64_t)size;
    s->features = NULL;
    return true;
}

bool ff_vive_ftp_prepare(uint64_t ref)
{
    FTPSession *op = (FTPSession *)(uintptr_t)ref;
    FTPContext *s = op->s;
    char auth[MAX_URL_SIZE], host[MAX_URL_SIZE];
    uint64_t user, password, colon, port;
    av_url_split(NULL, 0, auth, sizeof(auth), host, sizeof(host), &s->server_control_port,
                 op->path, MAX_URL_SIZE, op->url);
    if (!vive_url_ftp_login((uint8_t *)auth, strlen(auth), s->option_user != NULL,
                            s->server_control_port, &user, &password, &colon, &port))
        return false;
    s->server_control_port = (int)port;
    const char *secret = password == 2 ? auth + colon + 1 :
                         password == 1 ? s->option_password :
                         (s->anonymous_password ? s->anonymous_password : "nopassword");
    s->password = password == 2 ? ff_urldecode(secret, 0) : av_strdup(secret);
    if (user == 2) {
        auth[colon] = 0;
        s->user = ff_urldecode(auth, 0);
    } else {
        s->user = av_strdup(user ? s->option_user : "anonymous");
    }
    s->hostname = av_strdup(host);
    return s->hostname && s->user && (!secret || s->password);
}

bool ff_vive_ftp_path(uint64_t ref)
{
    FTPSession *op = (FTPSession *)(uintptr_t)ref;
    char *joined = av_append_path_component(op->s->path, op->path);
    if (!joined) return false;
    av_freep(&op->s->path);
    op->s->path = joined;
    return true;
}

bool ff_vive_ftp_socket_state(uint64_t ref, uint64_t data, uint64_t *connected, uint64_t *writing, uint64_t *pos)
{
    FTPSession *op = (FTPSession *)(uintptr_t)ref;
    *connected = (data ? op->s->conn_data : op->s->conn_control) != NULL;
    *writing = !!(op->h->flags & AVIO_FLAG_WRITE);
    *pos = op->s->position;
    return true;
}

bool ff_vive_ftp_socket_open(uint64_t ref, uint64_t data, uint64_t *status)
{
    FTPSession *op = (FTPSession *)(uintptr_t)ref;
    FTPContext *s = op->s;
    URLContext *h = op->h;
    AVDictionary *options = NULL;
    char url[CONTROL_BUFFER_SIZE];
    ff_url_join(url, sizeof(url), "tcp", NULL, s->hostname,
                data ? s->server_data_port : s->server_control_port, NULL);
    if (s->rw_timeout != -1) av_dict_set_int(&options, "timeout", s->rw_timeout, 0);
    *status = ffurl_open_whitelist(data ? &s->conn_data : &s->conn_control, url,
                                   data ? h->flags : AVIO_FLAG_READ_WRITE,
                                   &h->interrupt_callback, &options, h->protocol_whitelist, h->protocol_blacklist, h);
    av_dict_free(&options);
    return true;
}

bool ff_vive_ftp_socket_close(uint64_t ref, uint64_t data)
{
    FTPContext *s = ((FTPSession *)(uintptr_t)ref)->s;
    ffurl_closep(data ? &s->conn_data : &s->conn_control);
    return true;
}

bool ff_vive_ftp_session_notice(uint64_t ref, uint64_t kind)
{
    static const char *const messages[] = {
        "Cannot open control connection\n", "FTP server not ready for new users\n",
        "Pure-FTPd server is used as an output protocol. It is known issue this implementation may produce incorrect content and it cannot be fixed at this moment.",
        "FTP authentication failed\n", "Set content type failed\n", "Reconnect failed.\n"
    };
    av_log(((FTPSession *)(uintptr_t)ref)->h, kind == 2 ? AV_LOG_WARNING : AV_LOG_ERROR, "%s", messages[kind]);
    return true;
}
