most_probe_source := $(dir $(lastword $(MAKEFILE_LIST)))probe.c
most_include := -DHAVE_AV_CONFIG_H -DBUILDING_avformat -I. -I"$(SRC_PATH)" -I"$(SRC_PATH)/libavformat"

most-write-probe.o: $(most_probe_source) libavformat/movenc.o
	$(CC) $(CPPFLAGS) $(CFLAGS) $(most_include) -DMOST_WRITE -c "$(most_probe_source)" -o $@
most-read-probe.o: $(most_probe_source) libavformat/mov.o
	$(CC) $(CPPFLAGS) $(CFLAGS) $(most_include) -DMOST_READ -c "$(most_probe_source)" -o $@
mov-stereo-probe: $(most_probe_source) most-write-probe.o most-read-probe.o $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) $(most_include) -c "$(most_probe_source)" -o most-probe-main.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) most-probe-main.o most-write-probe.o most-read-probe.o $(FF_EXTRALIBS))
