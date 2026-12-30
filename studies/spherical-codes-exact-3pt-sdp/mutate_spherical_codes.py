"""Negative tests. Only the verifier's own Invalid counts as rejection."""
import ast
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
from fractions import Fraction as Q

ROOT = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("verifier", ROOT/"verify_spherical_codes.py")
v = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)


def audit():
    nodes = list(ast.walk(ast.parse((ROOT/"verify_spherical_codes.py").read_text())))
    banned = (ast.Div, ast.Assert)
    modules = set()
    for node in nodes:
        if isinstance(node,banned) or (isinstance(node,ast.Constant) and type(node.value) in (float,complex)):
            raise ValueError("forbidden syntax")
        if isinstance(node,ast.Name) and node.id in {"float","eval","exec","__import__"}:
            raise ValueError("forbidden name")
        if isinstance(node,ast.Import):
            modules.update(k.name for k in node.names)
        if isinstance(node,ast.ImportFrom):
            modules.add(node.module)
    if modules-{"fractions","json","hashlib","math","pathlib","sys","os"}:
        raise ValueError("imports")
    print("AST OK. Imports",*sorted(modules))
    print("Float literals 0. True divisions 0. Assertions 0. Float calls 0.")


def main():
    audit()
    base = {}
    for name in ("ico","e8","cell24"):
        o = v.load((ROOT/"certificates"/(name+".json")).read_bytes())
        v.verify(o)
        base[name] = o
    killed = set()
    def kill(label,run):
        if label in killed:
            raise ValueError("duplicate mutation")
        try:
            run()
        except v.Invalid:
            print("KILL",label)
            killed.add(label)
            return
        raise ValueError("survivor "+label)

    def change(label,name,path,fn):
        obj = copy.deepcopy(base[name])
        t = obj
        for k in path[:-1]:
            t = t[k]
        t[path[-1]] = fn(t[path[-1]]) if callable(fn) else fn
        kill(label,lambda:v.verify(v.load(json.dumps(obj).encode())))

    bad = [
        ("negative a",["a",0],"-1"),("a magnitude",["a",1],"24"),
        ("missing harmonic",["F"],[]),("nonzero LP harmonic",["F",0,0,0],"1"),
        ("changed multiplicity",["a"],lambda t:t[:-1]),
        ("swap dimension",["d"],7),("dimension range",["d"],1),
        ("domain enlargement",["s"],"3/5"),("endpoint collapse",["s"],"-1"),
        ("domain beyond sphere",["s"],"2"),("objective drift",["U"],"241"),
        ("false floor",["floor"],239),("Tammes index",["N"],240),
        ("radial degree",["D"],5),("null pivot row",["P",0,1,0],"1"),
        ("interval Gram diagonal",["P",1,2,2],"-1"),
        ("interval Gram off diagonal",["P",1,1,0],"200"),
        ("pair identity with PSD",["P",0,0,0],"1"),
        ("ragged PSD",["P",0,2],["0"]),
        ("boolean dimension",["d"],True),("boolean rational",["a",1],False),
        ("null matrix",["P"],None),("integer rational",["U"],240),
        ("unreduced",["s"],"2/4"),("unit denominator",["U"],"240/1"),
        ("negative zero",["B",0,0],"-0"),("zero denominator",["s"],"1/0"),
        ("padded numerator",["s"],"01/2"),("plus sign",["s"],"+1/2"),
        ("Unicode digits",["s"],"１/２"),("rational whitespace",["s"],"1/2 "),
        ("decimal string",["s"],"0.5"),("giant rational",["s"],"1"*301),
        ("double slash",["s"],"1//2"),("array as domain",["s"],[]),
        ("unknown SOS type",["style"],"none"),("path injection",["id"],"../x")]
    for label,path,x in bad:
        change(label,"e8",path,x)

    def bump(x):
        return str(Q(x)+Q(1,10**60))
    for label,path,x in [
        ("negative F pivot",["F",1,0,0],"-1"),
        ("indefinite F minor",["F",2,1,0],"99999"),
        ("B determinant",["B",1,0],"999"),
        ("negative trivariate Gram",["G","G00",0,0],"-1"),
        ("indefinite localizer",["G","G40",1,0],"1234567"),
        ("pair harmonic perturbation",["F",1,0,0],bump),
        ("triangle coefficient",["G","G10",0,0],bump),
        ("deleted localizer",["G"],lambda g:{k:v for k,v in g.items() if k!="G30"}),
        ("patch coefficient",["patch",0,3],bump),
        ("patch duplicate",["patch"],lambda p:p+[p[0]]),
        ("patch outside degree",["patch",0,1],22),
        ("patch sign",["patch",1,3],lambda x:str(-Q(x))),
        ("negative patch constant",["patch",-1,3],"-1"),
        ("contact basis swap",["style"],"bv")]:
        change(label,"cell24",path,x)
    raw = (ROOT/"certificates/e8.json").read_bytes()
    for label,b in [
        ("bad UTF8",b'\xff'),("truncated",raw[:-5]),("deep nesting",b'['*5000+b']'*5000),
        ("depth cap",b'['*20+b'1'+b']'*20),("huge int",b'9'*8000),
        ("duplicate key",b'{"d":8,'+raw[1:]),("nested duplicate",b'{"z":{"x":1,"x":1}}'),
        ("extra field",b'{"x":2,'+raw[1:]),("fractional JSON",b'1.5'),
        ("scientific notation",b'5e-5'),("NaN",b'NaN'),("infinity",b'Infinity'),
        ("trailing data",raw+b'0'),("top-level string",b'"ok"')]:
        kill(label,lambda:v.verify(v.load(b)))
    kill("certificate swap",lambda:v.check_row("ico",v.catalog()["ico"],raw))
    other = dict(base["e8"],N=241)
    kill("catalog binding",lambda:v.check_row("e8",v.catalog()["e8"],json.dumps(other).encode()))
    ref = v.load((ROOT/"lp_obstructions.json").read_bytes())["b4"]
    v.obstruction(ref,4,Q(12,25),22)
    for label,x in [("outside support","1/2"),("violated moment","-1")]:
        kill(label,lambda:v.obstruction([24,[[x,"23"]]],4,Q(12,25),22))
    kill("negative LP weight",lambda:v.obstruction([24,[["0","24"],["1/3","-1"]]],4,Q(12,25),22))
    kill("LP mass",lambda:v.obstruction([24,[["0","22"]]],4,Q(12,25),22))
    path = "certificates/e8.json"
    line = (hashlib.sha256(raw).hexdigest()+"  "+path+"\n").encode()
    def check(data):
        v.manifest(data,expected={path})
    check(line)
    kill("SHA256SUMS digest",lambda:check(b"f"*64+line[64:]))
    kill("SHA256SUMS duplicate",lambda:check(line*2))
    kill("SHA256SUMS traversal",lambda:check(line[:66]+b"../x\n"))
    kill("SHA256SUMS omission",lambda:check(b""))
    print("PASS",len(killed),"families killed. 0 survivors.")


if __name__=="__main__":
    main()
