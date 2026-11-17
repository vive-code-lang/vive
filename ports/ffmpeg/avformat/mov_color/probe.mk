colr_probe_source := $(dir $(lastword $(MAKEFILE_LIST)))probe.c
colr_include := -DHAVE_AV_CONFIG_H -DBUILDING_avformat -I. -I"$(SRC_PATH)" -I"$(SRC_PATH)/libavformat"

colr-write-probe.o: $(colr_probe_source) libavformat/movenc.o
	$(CC) $(CPPFLAGS) $(CFLAGS) $(colr_include) -DCOLR_WRITE -c "$(colr_probe_source)" -o $@
colr-read-probe.o: $(colr_probe_source) libavformat/mov.o
	$(CC) $(CPPFLAGS) $(CFLAGS) $(colr_include) -DCOLR_READ -c "$(colr_probe_source)" -o $@
mov-color-probe: $(colr_probe_source) colr-write-probe.o colr-read-probe.o $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) $(colr_include) -c "$(colr_probe_source)" -o colr-probe-main.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) colr-probe-main.o colr-write-probe.o colr-read-probe.o $(FF_EXTRALIBS))
