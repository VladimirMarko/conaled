import os
import sys


def charge(event, args):
    if event == 'subprocess.Popen':
        argv = args[1]
        if argv[0] == "lean" or argv[:3] == ["lake", "env", "lean"]:
            with open(os.environ["CHARGE"], "a") as log:
                print(" ".join(map(str, argv)), file=log)


sys.addaudithook(charge)
