from pylogics.syntax.base import Logic, Not, And, Or, FalseFormula, TrueFormula
from pylogics.syntax.pltl import Atomic as PltlAtomic, PropositionalTrue as PltlTrue, PropositionalFalse as PltlFalse
from pylogics.syntax.pltl import Before, Since, Once, Historically, Formula as PLTLFormula, WeakSince, WeakBefore
from pylogics.syntax.ltl import Atomic as LtlAtomic, PropositionalTrue as LtlTrue, PropositionalFalse as LtlFalse
from pylogics.syntax.ltl import Next, Until, Formula as LTLFormula
import random

unaryLTLOperators = [Next, Not]
binaryLTLOperators = [Until, And, Or]
bynaryPropOperators = [And, Or]

def randomLTLfFormula(maxDepth: int, layerWidth: int, atPropsNum: int) -> tuple[LTLFormula, int]:
    letters = list(range(atPropsNum))
    
    f, nOps = randomLTLfFormulaRec(maxDepth, letters)
    for i in range(layerWidth):
        if random.random() < 0.85:   
            op = random.sample(bynaryPropOperators, 1)[0]

            phi2, nOps2 = randomLTLfFormulaRec(maxDepth, letters)
            
            f = op(f, phi2)
            nOps += nOps2 + 1
                
    return randomLTLfFormulaRec(maxDepth, letters)
    
def randomLTLfFormulaRec(depth: int, letters: list[int]) -> tuple[LTLFormula, int]:
    if depth == 0:
        if random.random() < 0.80:
            lidx = random.sample(letters, 1)[0]
            
            letter = chr(ord("a") + lidx)
            
            return (LtlAtomic(letter) , 1)
        else:
            return (LtlTrue() if random.random() < 0.5 else LtlFalse(), 1)
    
    elif depth == 1 or random.random() < 0.25:
        phi, nOps = randomLTLfFormulaRec(depth - 1, letters)
        
        op = random.sample(unaryLTLOperators, 1)[0]
        
        return op(phi), nOps + 1
    
    else:
        if random.random() < 2 / 5:
            op = random.sample(unaryLTLOperators, 1)[0]

            phi, nOps = randomLTLfFormulaRec(depth - 1, letters)
    
            return op(phi), nOps + 1
        
        else:
            op = random.sample(binaryLTLOperators, 1)[0]

            phi1, nOps1 = randomLTLfFormulaRec(depth - 1, letters)
            phi2, nOps2 = randomLTLfFormulaRec(depth - 1, letters)
    
            return op(phi1, phi2), nOps1 + nOps1 + 1

if __name__ == "__main__":
    from Translator import Translator
    
    T = Translator()
    
    # f, size = randomLTLfFormula(3, 2)
    # f_str = T.LTLtoBlackSyntax(f)
    
    # print(f)
    # print("Size:", size)
    # past_f, times = T.ltlToPltl(f_str, timeProc=True)
    # print("Times:", times)
    # with open("out.txt", "w") as f:
    #     f.write(T.blackEquivalence(f, past_f))
    from collections import defaultdict
    import matplotlib
    import numpy as np
    matplotlib.use("TkAgg")

    import matplotlib.pyplot as plt   
     
    dimensioni = []

    tempi1 = []
    tempi2 = []
    tempi3 = []

    # random.seed(6868)
    for i in range(150):
        f, size = randomLTLfFormula(random.randint(4, 5), 3, 2)
        print("i:", i, "size:", size)
        
        try:
            past_f, times = T.ltlToPltl(T.LTLtoBlackSyntax(f), timeProc=True)
        except:
            print("f:", T.LTLtoBlackSyntax(f))
            continue
        
        assert times != None
        
        dimensioni.append(size)
        tempi1.append(times[0])
        tempi2.append(times[1])
        tempi3.append(times[2])

    # Scatter plot
    plt.figure(figsize=(8, 5))

    g1 = defaultdict(list)
    g2 = defaultdict(list)
    g3 = defaultdict(list)
    
    for d, t1, t2, t3 in zip(dimensioni, tempi1, tempi2, tempi3):
        g1[d].append(t1)
        g2[d].append(t2)
        g3[d].append(t3)

    dim_uniche = sorted(set(dimensioni))

    m1 = [np.mean(g1[d]) for d in dim_uniche]
    m2 = [np.mean(g2[d]) for d in dim_uniche]
    m3 = [np.mean(g3[d]) for d in dim_uniche]
    
    plt.scatter(dim_uniche, m1, label='Creazione DFA')
    plt.scatter(dim_uniche, m2, label='Creazione CD')
    plt.scatter(dim_uniche, m3, label='Sintesi formula')

    plt.plot(dim_uniche, m1)
    plt.plot(dim_uniche, m2)
    plt.plot(dim_uniche, m3)

    plt.xlabel("Dimensione")
    plt.ylabel("Tempo medio")
    plt.legend()
    plt.grid(True)
    plt.show()