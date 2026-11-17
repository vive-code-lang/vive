vvc_sao_oracle := $(dir $(lastword $(MAKEFILE_LIST)))check_pixels.c

vvc-sao-ctu-check: $(vvc_sao_oracle) $(VIVE_VVC_SAO_LIBRARY) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -I"$(SRC_PATH)/libavcodec" -c "$(vvc_sao_oracle)" -o $@.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) $@.o "$(VIVE_VVC_SAO_LIBRARY)" $(FF_EXTRALIBS))
