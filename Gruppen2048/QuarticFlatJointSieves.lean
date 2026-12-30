module

public import Gruppen2048.QuarticFlatJointRun

/-! The two-kernel sieves for the eleven radical actions. -/

@[expose] public section

namespace Gruppen2048.Binary.Fourth.Flat.Joint

open Third Third.Pairing

set_option Elab.async false
set_option maxHeartbeats 45000000
set_option maxRecDepth 8192

def positive0 : List TestWord := [([],0,1),([],1,1),([],2,1),([],3,1),([2,1],0,8)]

def negative0 : List TestWord := [([1],0,2),([1],2,2),([2],0,2),([2],1,2),([3],0,2),([3],1,2)]

theorem sieve0 : checkSieve 2 [1,2] positive0 negative0 = true := by decide +kernel

def positive1 : List TestWord := [([],0,1),([],1,1),([],2,1),([],3,1)]

def negative1 : List TestWord := [([3],0,2),([3],1,2)]

theorem sieve1 : checkSieve 2 [2,1] positive1 negative1 = true := by decide +kernel

def positive2 : List TestWord := [([],0,1),([],1,1),([],2,1),([],3,1)]

def negative2 : List TestWord := [([2,1],0,4)]

theorem sieve2 : checkSieve 2 [2,3] positive2 negative2 = true := by decide +kernel

def positive3 : List TestWord := [([],0,1)]

def negative3 : List TestWord := []

theorem sieve3 : checkSieve 0 [] positive3 negative3 = true := by decide +kernel

def positive4 : List TestWord := [([],0,1),([],1,1),([],2,1),([],3,1),([],4,1),([],5,1),([],6,1),([],7,1),([2,1],0,8),([2,1],4,8),([4,1],0,8),([4,1],2,8),([6,1],0,8),([6,1],2,8),([4,2],0,8),([4,2],1,8),([5,2],0,8),([5,2],1,8),([4,3],0,8),([4,3],1,8),([5,3],0,8),([5,3],1,8)]

def negative4 : List TestWord := [([1],0,2),([1],2,2),([1],4,2),([1],6,2),([2],0,2),([2],1,2),([2],4,2),([2],5,2),([3],0,2),([3],1,2),([3],4,2),([3],5,2),([4],0,2),([4],1,2),([4],2,2),([4],3,2),([5],0,2),([5],1,2),([5],2,2),([5],3,2),([6],0,2),([6],1,2),([6],2,2),([6],3,2),([7],0,2),([7],1,2),([7],2,2),([7],3,2),([4,2,1],0,64)]

theorem sieve4 : checkSieve 3 [1,2,4] positive4 negative4 = true := by decide +kernel

def positive5 : List TestWord := [([],0,1),([],1,1),([],2,1),([],3,1),([],4,1),([],5,1),([],6,1),([],7,1),([4,2,1],0,8)]

def negative5 : List TestWord := [([1],0,2),([1],2,2),([1],4,2),([1],6,2),([4,2],0,4),([4,2],1,4)]

theorem sieve5 : checkSieve 3 [1,4,6] positive5 negative5 = true := by decide +kernel

def positive6 : List TestWord := [([],0,1),([],1,1),([],2,1),([],3,1),([],4,1),([],5,1),([],6,1),([],7,1),([4,3],0,8),([4,3],1,8)]

def negative6 : List TestWord := [([3],0,2),([3],1,2),([3],4,2),([3],5,2),([4],0,2),([4],1,2),([4],2,2),([4],3,2),([7],0,2),([7],1,2),([7],2,2),([7],3,2)]

theorem sieve6 : checkSieve 3 [2,1,4] positive6 negative6 = true := by decide +kernel

def positive7 : List TestWord := [([],0,1),([],1,1),([],2,1),([],3,1),([],4,1),([],5,1),([],6,1),([],7,1)]

def negative7 : List TestWord := [([5],0,2),([5],1,2),([5],2,2),([5],3,2)]

theorem sieve7 : checkSieve 3 [2,4,7] positive7 negative7 = true := by decide +kernel

def positive8 : List TestWord := [([],0,1),([],1,1),([],2,1),([],3,1),([],4,1),([],5,1),([],6,1),([],7,1)]

def negative8 : List TestWord := [([4,2,1],0,8)]

theorem sieve8 : checkSieve 3 [2,4,3] positive8 negative8 = true := by decide +kernel

def positive9 : List TestWord := [([],0,1),([],1,1),([],2,1),([],3,1),([],4,1),([],5,1),([],6,1),([],7,1)]

def negative9 : List TestWord := [([4,2,1],0,8)]

theorem sieve9 : checkSieve 3 [2,4,5] positive9 negative9 = true := by decide +kernel

def positive10 : List TestWord := [([],0,1),([],1,1)]

def negative10 : List TestWord := [([1],0,2)]

theorem sieve10 : checkSieve 1 [1] positive10 negative10 = true := by decide +kernel

end Gruppen2048.Binary.Fourth.Flat.Joint
