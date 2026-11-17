mkst_probe_source := $(dir $(lastword $(MAKEFILE_LIST)))probe.c
mkst_include := -DHAVE_AV_CONFIG_H -DBUILDING_avformat -I. -I"$(SRC_PATH)" -I"$(SRC_PATH)/libavformat"

mkst-write-probe.o: $(mkst_probe_source) libavformat/matroskaenc.o
	$(CC) $(CPPFLAGS) $(CFLAGS) $(mkst_include) -DMKST_WRITE -c "$(mkst_probe_source)" -o $@
mkst-read-probe.o: $(mkst_probe_source) libavformat/matroskadec.o
	$(CC) $(CPPFLAGS) $(CFLAGS) $(mkst_include) -DMKST_READ -c "$(mkst_probe_source)" -o $@
mkv-stereo-probe: $(mkst_probe_source) mkst-write-probe.o mkst-read-probe.o $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) $(mkst_include) -c "$(mkst_probe_source)" -o mkst-probe-main.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) mkst-probe-main.o mkst-write-probe.o mkst-read-probe.o $(FF_EXTRALIBS))
