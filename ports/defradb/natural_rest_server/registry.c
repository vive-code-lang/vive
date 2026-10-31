// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#define _GNU_SOURCE
#include "registry.h"

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <unistd.h>

bool vive_natural_schema_version_order(const uint8_t *, size_t, const uint8_t *, size_t, uint64_t *);

static char *path_join(const char *base, const char *leaf) {
    size_t n = strlen(base) + strlen(leaf) + 2;
    char *path = malloc(n);
    if (path) snprintf(path, n, "%s/%s", base, leaf);
    return path;
}

static struct collection *new_collection(const char *directory) {
    struct collection *entry = calloc(1, sizeof(*entry));
    if (entry) {
        entry->store = path_join(directory, "documents.store");
        if (!entry->store) { free(entry); return NULL; }
    }
    return entry;
}

static void free_collection(struct collection *entry) {
    if (entry) { free(entry->store); free(entry); }
}

static bool insert(struct registry *registry, struct collection *entry) {
    struct collection **at = &registry->first;
    while (*at) {
        const struct schema *prior = &(*at)->schema;
        uint64_t order;
        if (prior->version_prefix != entry->schema.version_prefix) {
            order = prior->version_prefix < entry->schema.version_prefix ? 0 : 2;
        } else if (!vive_natural_schema_version_order(prior->bind, prior->bind_size,
                entry->schema.bind, entry->schema.bind_size, &order)) {
            return false;
        }
        if (order != 0) break;
        at = &(*at)->next;
    }
    entry->next = *at;
    *at = entry;
    return true;
}

struct collection *registry_find(struct registry *registry, const uint8_t *name, size_t length) {
    for (struct collection *entry = registry->first; entry; entry = entry->next)
        if (entry->schema.name_size == length && !memcmp(entry->schema.name, name, length))
            return entry;
    return NULL;
}

bool registry_read_metadata(struct collection *entry) {
    uint8_t work[NATURAL_COLLECTION_METADATA_WORK];
    uint64_t status;
    return vive_natural_collection_metadata(entry->schema.sdl, entry->schema.sdl_size,
        NULL, 0, 0, entry->metadata, sizeof(entry->metadata), work, sizeof(work),
        &status, &entry->metadata_size) && status == 200;
}

static bool load_collection(struct registry *registry, const char *parent, int parent_fd,
                            const char *name, const char *client, registry_check_store check_store) {
    struct stat subdir;
    if (fstatat(parent_fd, name, &subdir, AT_SYMLINK_NOFOLLOW) < 0 || !S_ISDIR(subdir.st_mode) ||
        registry_find(registry, (const uint8_t *)name, strlen(name))) return false;
    char *dir = path_join(parent, name);
    if (!dir) return false;
    char *sdl = path_join(dir, "schema.graphql");
    struct collection *entry = new_collection(dir);
    struct stat st;
    bool ok = sdl && entry && rest_read_schema(sdl, &entry->schema) &&
              !strcmp(name, (const char *)entry->schema.name) &&
              lstat(entry->store, &st) == 0 && S_ISREG(st.st_mode) && st.st_size > 0 &&
              check_store(client, entry->store, &entry->schema, false);
    if (ok) ok = registry_read_metadata(entry);
    if (ok) ok = insert(registry, entry);
    if (!ok) free_collection(entry);
    free(sdl);
    free(dir);
    return ok;
}

void registry_close(struct registry *registry) {
    while (registry->first) {
        struct collection *entry = registry->first;
        registry->first = entry->next;
        free_collection(entry);
    }
    if (registry->fd >= 0) close(registry->fd);
    registry->fd = -1;
}

static bool load_directory(struct registry *registry, const char *path, int fd, const char *group,
                           const char *client, registry_check_store check_store) {
    DIR *dir = fdopendir(fd);
    if (!dir) { close(fd); return false; }
    size_t members = 0;
    bool has_first = false, ok = true;
    while (ok) {
        errno = 0;
        struct dirent *item = readdir(dir);
        if (!item) { ok = errno == 0; break; }
        const char *name = item->d_name;
        if (name[0] == '.') continue;
        if (!group && name[0] == '@') {
            char *child = path_join(path, name);
            int child_fd = child ? openat(fd, name, O_RDONLY | O_DIRECTORY | O_CLOEXEC | O_NOFOLLOW) : -1;
            ok = child_fd >= 0 && load_directory(registry, child, child_fd, name + 1, client, check_store);
            free(child);
        } else {
            ok = load_collection(registry, path, fd, name, client, check_store);
            ++members;
            if (group && !strcmp(name, group)) has_first = true;
        }
    }
    if (closedir(dir)) ok = false;
    return ok && (!group || (members >= 2 && has_first));
}

bool registry_open(struct registry *registry, const char *path, const char *client,
                   registry_check_store check_store) {
    registry->path = path;
    registry->fd = open(path, O_RDONLY | O_DIRECTORY | O_CLOEXEC | O_NOFOLLOW);
    if (registry->fd < 0) return false;
    if (flock(registry->fd, LOCK_EX | LOCK_NB) == 0) {
        int scan = fcntl(registry->fd, F_DUPFD_CLOEXEC, 0);
        if (scan >= 0 && load_directory(registry, path, scan, NULL, client, check_store)) return true;
    }
    registry_close(registry);
    return false;
}

static bool write_schema(const char *path, const struct schema *schema) {
    int fd = open(path, O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, 0600);
    if (fd < 0) return false;
    FILE *file = fdopen(fd, "wb");
    if (!file) { close(fd); return false; }
    bool ok = fwrite(schema->sdl, 1, schema->sdl_size, file) == schema->sdl_size &&
              fflush(file) == 0 && fsync(fd) == 0;
    return fclose(file) == 0 && ok;
}

static bool sync_path(const char *path, int flags) {
    int fd = open(path, O_RDONLY | O_CLOEXEC | flags);
    if (fd < 0) return false;
    bool ok = fsync(fd) == 0;
    return close(fd) == 0 && ok;
}

static bool materialize(const char *directory, const struct schema *schema, const char *client,
                        registry_check_store check_store) {
    char *sdl = path_join(directory, "schema.graphql");
    char *store = path_join(directory, "documents.store");
    bool ok = sdl && store && write_schema(sdl, schema) && check_store(client, store, schema, true) &&
              sync_path(store, 0) && sync_path(directory, O_DIRECTORY);
    free(sdl);
    free(store);
    return ok;
}

static void remove_staged(const char *directory, bool nested) {
    int fd = open(directory, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    if (fd >= 0) {
        unlinkat(fd, "schema.graphql", 0);
        unlinkat(fd, "documents.store", 0);
        close(fd);
    }
    if (nested) rmdir(directory);
}

struct staged_member {
    struct collection *entry;
    char *directory;
};

static bool names_available(struct registry *registry, const struct registry_member *members,
                            size_t count) {
    for (size_t i = 0; i < count; ++i) {
        const struct schema *schema = members[i].schema;
        if (registry_find(registry, schema->name, schema->name_size)) return false;
        for (size_t j = 0; j < i; ++j)
            if (!strcmp((const char *)schema->name, (const char *)members[j].schema->name)) return false;
    }
    return count != 0;
}

bool registry_create_many(struct registry *registry, const struct registry_member *members,
                          size_t count, const char *client, registry_check_store check_store) {
    if (!names_available(registry, members, count)) return false;
    bool group = count > 1;
    char leaf[1 + sizeof(members[0].schema->name)];
    snprintf(leaf, sizeof(leaf), "%s%s", group ? "@" : "", (const char *)members[0].schema->name);
    char *destination = path_join(registry->path, leaf);
    char *stage = path_join(registry->path, ".new-XXXXXX");
    struct staged_member *pending = calloc(count, sizeof(*pending));
    bool staged = false, published = false, synced = false;
    if (!destination || !stage || !pending || !mkdtemp(stage)) goto done;
    staged = true;
    for (size_t i = 0; i < count; ++i) {
        const struct registry_member *member = &members[i];
        const char *name = (const char *)member->schema->name;
        char *final_dir = group ? path_join(destination, name) : strdup(destination);
        pending[i].directory = group ? path_join(stage, name) : strdup(stage);
        pending[i].entry = final_dir ? new_collection(final_dir) : NULL;
        free(final_dir);
        struct collection *entry = pending[i].entry;
        const char *dir = pending[i].directory;
        if (!entry || !dir || (group && mkdir(dir, 0700) < 0) ||
            !materialize(dir, member->schema, client, check_store)) goto done;
        entry->schema = *member->schema;
        memcpy(entry->metadata, member->metadata, member->metadata_size);
        entry->metadata_size = member->metadata_size;
    }
    if ((group && !sync_path(stage, O_DIRECTORY)) ||
        renameat2(AT_FDCWD, stage, AT_FDCWD, destination, RENAME_NOREPLACE) < 0) goto done;
    // All names are visible after rename, even if the root sync fails.
    published = true;
    synced = fsync(registry->fd) == 0;
done:
    if (pending) {
        for (size_t i = 0; i < count; ++i) {
            if (published) {
                if (!insert(registry, pending[i].entry)) {
                    free_collection(pending[i].entry);
                    synced = false;
                }
            } else {
                if (pending[i].directory) remove_staged(pending[i].directory, group);
                free_collection(pending[i].entry);
            }
            free(pending[i].directory);
        }
    }
    if (staged && !published) rmdir(stage);
    free(pending);
    free(stage);
    free(destination);
    return synced;
}

bool registry_create(struct registry *registry, const struct schema *schema, const char *client,
                     registry_check_store check_store, const uint8_t *metadata, size_t metadata_size) {
    const struct registry_member member = {schema, metadata, metadata_size};
    return registry_create_many(registry, &member, 1, client, check_store);
}
